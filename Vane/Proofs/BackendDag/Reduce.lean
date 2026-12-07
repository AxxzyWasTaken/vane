module

public import Vane.Proofs.BackendDag.Core
import all Vane.Pool
import all Vane.Backend.ValidateDag

public section

/-!
# Soundness of Verified Reduction Validators (`validateDagPeReduce_sound`, `validateDagNeChannelReduce_sound`)

Proves single-task soundness of `validateDagPeReduce` and `validateDagNeChannelReduce` against
`Vane.Spec.Machine.stepPeReduce` and `Vane.Spec.Machine.stepNeChannelReduce`, together with
`PeRedDstPort` geometry/disjointness and reduction cell congruence helpers.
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

private theorem peReduceKind_eq_of_beq {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a; cases b
  change instBEqPeReduceKind.beq _ _ = true at h
  unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem neChannelReduceKind_eq_of_beq {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
    simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h <;>
    first | rfl | cases h | exact congrArg _ (decide_eq_true_eq.mp h)

private theorem evalPeReduceCell_congr {sH sD w : Nat} {kind : PeReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ h < sH, ∀ d < sD, ∀ x < w, readIn1 h d x = readIn2 h d x) :
    evalPeReduceCell sH sD w kind readIn1 = evalPeReduceCell sH sD w kind readIn2 := by
  unfold evalPeReduceCell
  split
  · dsimp only; congr 1
    apply list_foldl_congr; intro _ h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro _ d hd; rw [List.mem_range] at hd
    apply list_foldl_congr; intro _ x hx; rw [List.mem_range] at hx
    rw [hRead h hh d hd x hx]
  · dsimp only
    apply congrArg (fun acc0 =>
      let acc1 := match kind.scale? with | some sc => peRedMul11 acc0 sc | none => acc0
      let acc2 := match kind.eps? with | some e => peRedAdd24 acc1 e | none => acc1
      evalPeRedPostOp kind.postOp acc2)
    apply list_foldl_congr; intro _ h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply congrArg (peRedAdd24 accD)
    apply congrArg (fun p : F16Exact × F16Exact => peRedAdd24 p.1 p.2)
    apply list_foldl_congr; intro p s _
    have hPreEq : ∀ x,
        (if x < w then
          let v := F16Exact.ofBits (readIn1 h d x)
          if (kind.preOp == 0x1c) = true then { v with neg := false }
          else if (kind.preOp == 0x01) = true then peRedMul11 v v else v
        else ⟨false, 0, 0⟩) =
        (if x < w then
          let v := F16Exact.ofBits (readIn2 h d x)
          if (kind.preOp == 0x1c) = true then { v with neg := false }
          else if (kind.preOp == 0x01) = true then peRedMul11 v v else v
        else ⟨false, 0, 0⟩) := fun x => by
      by_cases hx : x < w
      · simp only [hx, ↓reduceIte, hRead h hh d hd x hx]
      · simp [hx]
    apply congrArg (fun sv =>
      if (s % 2 == 0) = true then (peRedAdd24 p.1 sv, p.2) else (p.1, peRedAdd24 p.2 sv))
    apply list_foldl_congr; intro sv b _
    by_cases hoff : s * 32 + b * 8 ≥ w
    · simp [hoff]
    · simp only [hoff, ↓reduceIte, hPreEq]

private theorem evalNeChannelReducePixel_congr {cin oy ox : Nat} {kind : NeChannelReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ ch < cin, readIn1 ch oy ox = readIn2 ch oy ox) :
    evalNeChannelReducePixel cin kind readIn1 oy ox =
    evalNeChannelReducePixel cin kind readIn2 oy ox := by
  unfold evalNeChannelReducePixel
  cases kind <;> dsimp only
  · congr 1; exact list_foldl_congr fun _ ch hch => by rw [List.mem_range] at hch; rw [hRead ch hch]
  · congr 1; exact list_foldl_congr fun _ ch hch => by rw [List.mem_range] at hch; rw [hRead ch hch]
  · congr 2; exact list_foldl_congr fun _ ch hch => by rw [List.mem_range] at hch; rw [hRead ch hch]

private def peRedOutToHW (c _h : Nat) (rc rh : Bool) (ch r : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, r) else (r, ch)
  | false, true  => (0, ch)
  | true,  false => (0, r)
  | true,  true  => (0, 0)

private def peRedHwToIn (c h : Nat) (rc rh : Bool) (n ch h' d : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, ch) else (ch, n)
  | false, true  => (ch, h')
  | true,  false => (h', ch)
  | true,  true  => if c > h then (h', d) else (d, h')

private def PeRedL2Strides (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
  (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0)

private def PeRedDmaStrides (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
  (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0) ∧
  (sC > 1 → sN > 1 → p.cStride ≥ sN * p.nStride ∨ p.nStride ≥ sC * p.cStride)

private theorem ex_ite_stride_l2 {α : Type} {ws : Array DecodedWrite}
    {dim addr exp : Nat} {name e2 : String} {e1 : UInt32 → String}
    {k : Nat → Except String α} {r : α}
    (h : (if dim > 1 then
            reg ws addr name >>= fun w =>
              if (w.toNat != exp) = true then Except.error (e1 w) >>= k
              else pure w.toNat >>= k
          else
            if (ws.find? (·.byteAddr == addr)).isSome = true then Except.error e2 >>= k
            else pure 0 >>= k) = .ok r) :
    ∃ s, ((dim > 1 → s = exp) ∧ (dim ≤ 1 → s = 0)) ∧ k s = .ok r := by
  by_cases hd : dim > 1
  · simp only [hd, ↓reduceIte] at h
    obtain ⟨w, _, h⟩ := except_bind_ok_dag h
    by_cases hne : (w.toNat != exp) = true
    · simp only [hne, ↓reduceIte, bind, Except.bind] at h; cases h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
      exact ⟨w.toNat, ⟨fun _ => by simpa [bne_iff_ne] using hne, fun _ => by omega⟩, h⟩
  · simp only [hd, ↓reduceIte] at h
    by_cases hpre : (ws.find? (·.byteAddr == addr)).isSome = true
    · simp only [hpre, ↓reduceIte, bind, Except.bind] at h; cases h
    · simp only [hpre, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
      exact ⟨0, ⟨fun _ => by omega, fun _ => rfl⟩, h⟩

private theorem ex_ite_stride_dma {α : Type} {ws : Array DecodedWrite}
    {dim addr : Nat} {name e2 : String} {e1 : UInt32 → String}
    {k : Nat → Except String α} {r : α}
    (h : (if dim > 1 then
            reg ws addr name >>= fun w =>
              if (decide (w.toNat < 64) || w.toNat % 64 != 0) = true then Except.error (e1 w) >>= k
              else pure w.toNat >>= k
          else
            if (ws.find? (·.byteAddr == addr)).isSome = true then Except.error e2 >>= k
            else pure 0 >>= k) = .ok r) :
    ∃ s, ((dim > 1 → 64 ≤ s) ∧ (dim ≤ 1 → s = 0)) ∧ k s = .ok r := by
  by_cases hd : dim > 1
  · simp only [hd, ↓reduceIte] at h
    obtain ⟨w, _, h⟩ := except_bind_ok_dag h
    by_cases hbad : (decide (w.toNat < 64) || w.toNat % 64 != 0) = true
    · simp only [hbad, ↓reduceIte, bind, Except.bind] at h; cases h
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
      exact ⟨w.toNat, ⟨fun _ => hbad.1, fun _ => by omega⟩, h⟩
  · simp only [hd, ↓reduceIte] at h
    by_cases hpre : (ws.find? (·.byteAddr == addr)).isSome = true
    · simp only [hpre, ↓reduceIte, bind, Except.bind] at h; cases h
    · simp only [hpre, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
      exact ⟨0, ⟨fun _ => by omega, fun _ => rfl⟩, h⟩

private theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {dst : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok dst) :
    dst.base % 64 = 0 ∧
    (dst.isL2 = true → dst.target = .l2 ∧ PeRedL2Strides dst sN sC) ∧
    (dst.isL2 = false → (∀ a sp, dst.target ≠ .inputSurf a sp) ∧ PeRedDmaStrides dst sN sC) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  by_cases hL2 : (mode == portModeL2) = true
  · simp only [hL2, ↓reduceIte] at hOk
    obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hb64, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨cStr, hC, hOk⟩ := ex_ite_stride_l2 hOk
    obtain ⟨nStr, hN, hOk⟩ := ex_ite_stride_l2 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
    exact ⟨by simpa [bne_iff_ne] using hb64, fun _ => ⟨rfl, hC.1, hC.2, hN.1, hN.2⟩, fun hc => by cases hc⟩
  · simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : (mode == portModeDma) = true
    · simp only [hDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with | none => simp [hLo] at hOk | some wLo =>
      simp only [hLo] at hOk
      cases hHi : ws.find? (·.byteAddr == regResBaseHi) with | none => simp [hHi] at hOk | some wHi =>
      simp only [hHi] at hOk
      cases hSlot : wLo.barSlot with | none => simp [hSlot] at hOk | some slot =>
      simp only [hSlot] at hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      have ⟨hb64, hOk⟩ := ex_ite_bind_err_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      obtain ⟨cStr, hC, hOk⟩ := ex_ite_stride_dma hOk
      obtain ⟨nStr, hN, hOk⟩ := ex_ite_stride_dma hOk
      have ⟨hNoOvl, hOk⟩ := ex_ite_bind_err_dag hOk
      have hOvl : sC > 1 → sN > 1 → cStr ≥ sN * nStr ∨ nStr ≥ sC * cStr := by
        intro hc hn
        simp only [hc, hn, decide_true, Bool.true_and, Bool.not_eq_false',
          Bool.or_eq_true, decide_eq_true_eq] at hNoOvl
        exact hNoOvl
      obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
      cases bt with
      | surface s =>
        have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
        simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
        exact ⟨by simpa [bne_iff_ne] using hb64, (fun hc => by cases hc),
          fun _ => ⟨fun _ _ => by simp, hC.1, hC.2, hN.1, hN.2, hOvl⟩⟩
      | scratch sc =>
        have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
        simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
        exact ⟨by simpa [bne_iff_ne] using hb64, (fun hc => by cases hc),
          fun _ => ⟨fun _ _ => by simp, hC.1, hC.2, hN.1, hN.2, hOvl⟩⟩
      | kernel _ => cases hOk
      | configZero => cases hOk
    · simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

private theorem stride2_div_mod {x y dimX strX strY : Nat}
    (hx : x < dimX) (hPos : 0 < strX) (hMaj : dimX * strX ≤ strY) :
    (y * strY + x * strX) / strY = y ∧
    (y * strY + x * strX) % strY / strX = x ∧
    (y * strY + x * strX) % strY % strX = 0 := by
  have hxLt : x * strX < strY := by
    have := Nat.mul_le_mul_right strX hx; rw [Nat.succ_mul] at this; omega
  have ⟨hd, hm⟩ := div_mod_linear (a := y) hxLt
  exact ⟨hd, by rw [hm, Nat.mul_div_cancel _ hPos], by rw [hm, Nat.mul_mod_left]⟩

private theorem peRedDstPort_coordOf_offset {p : PeRedDstPort} {sN sC n c : Nat}
    (hL2 : p.isL2 = true → PeRedL2Strides p sN sC)
    (hDma : p.isL2 = false → PeRedDmaStrides p sN sC)
    (hn : n < sN) (hc : c < sC) :
    p.coordOf sN sC (p.offset n c) = some (n, c) := by
  have hcsPos : sC > 1 → 0 < p.cStride := fun h => by
    cases hli : p.isL2
    · have := (hDma hli).1 h; omega
    · have := (hL2 hli).1 h; omega
  have hnsPos : sN > 1 → 0 < p.nStride := fun h => by
    cases hli : p.isL2
    · have := (hDma hli).2.2.1 h; omega
    · have := (hL2 hli).2.2.1 h; omega
  unfold PeRedDstPort.coordOf PeRedDstPort.offset
  simp only [show ¬(p.base + n * p.nStride + c * p.cStride < p.base) by omega, ↓reduceIte,
    show p.base + n * p.nStride + c * p.cStride - p.base = n * p.nStride + c * p.cStride by omega]
  by_cases hn1 : sN = 1
  · have hn0 : n = 0 := by omega
    subst hn1 hn0
    by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0; simp
    · simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false, ↓reduceIte,
        Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_div_cancel _ (hcsPos (by omega)), Nat.mul_mod_left]; simp [hc]
  · by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0
      simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and, ↓reduceIte,
        Nat.zero_mul, Nat.add_zero]
      rw [Nat.mul_div_cancel _ (hnsPos (by omega)), Nat.mul_mod_left]; simp [hn]
    · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hMajor : p.cStride ≥ sN * p.nStride
      · simp only [hMajor, ↓reduceIte]
        have ⟨hd1, hd2, hm2⟩ := stride2_div_mod (y := c) hn (hnsPos (by omega)) hMajor
        rw [Nat.add_comm (n * p.nStride), hd1, hd2, hm2]; simp [hn, hc]
      · simp only [hMajor, ↓reduceIte]
        have hOther : p.nStride ≥ sC * p.cStride := by
          cases hli : p.isL2
          · exact ((hDma hli).2.2.2.2 (by omega) (by omega)).resolve_left hMajor
          · rw [(hL2 hli).1 (by omega), (hL2 hli).2.2.1 (by omega)]; exact Nat.le_refl _
        have ⟨hd1, hd2, hm2⟩ := stride2_div_mod (y := n) hc (hcsPos (by omega)) hOther
        rw [hd1, hd2, hm2]; simp [hn, hc]

private theorem mul_eq_of_dim_one_or_eq {i dim s1 s2 : Nat}
    (hi : i < dim) (h : dim = 1 ∨ s1 = s2) : i * s1 = i * s2 := by
  rcases h with rfl | rfl
  · have : i = 0 := by omega
    subst this; simp
  · rfl

private theorem mul_eq_of_gt_one {i dim s1 s2 : Nat}
    (hi : i < dim) (h : dim > 1 → s1 = s2) : i * s1 = i * s2 := by
  by_cases h1 : dim > 1
  · rw [h h1]
  · have : i = 0 := by omega
    subst this; simp

private theorem pred_mul_eq_of_dim_one_or_eq {dim s1 s2 : Nat}
    (h : dim = 1 ∨ s1 = s2) : (dim - 1) * s1 = (dim - 1) * s2 := by
  rcases h with rfl | rfl <;> simp

private theorem grid_extent_64 {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (a - 1) * (b * 64) + (b - 1) * 64 + 64 = a * b * 64 := by
  cases a with | zero => omega | succ a' =>
  cases b with | zero => omega | succ b' =>
    simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add]; omega

private theorem div_add_mod_comm (j s : Nat) : j / s * s + j % s = j := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod j s

private theorem div_add_mod2 (j s1 s2 : Nat) :
    j / s1 * s1 + j % s1 / s2 * s2 + j % s1 % s2 = j := by
  have h1 := div_add_mod_comm j s1
  have h2 := div_add_mod_comm (j % s1) s2
  omega

private theorem peRedDstPort_disjoint_outside {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → PeRedL2Strides p sN sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none ∧ p.inWrittenRow sN sC b = false := by
  rcases hDisj with hlt | hge
  · exact ⟨by unfold PeRedDstPort.coordOf; simp [hlt], by unfold PeRedDstPort.inWrittenRow; simp [hlt]⟩
  · have hExtBnd : ∀ n c rem, n < sN → c < sC → rem < (if p.isL2 then 16 else 64) →
        n * p.nStride + c * p.cStride + rem < p.extent sN sC := by
      intro n c rem hn hc hrem
      unfold PeRedDstPort.extent
      cases hli : p.isL2
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
        have h1 := Nat.mul_le_mul_right p.nStride (show n ≤ sN - 1 by omega)
        have h2 := Nat.mul_le_mul_right p.cStride (show c ≤ sC - 1 by omega)
        omega
      · simp only [hli, ↓reduceIte] at hrem ⊢
        have hge64 := alignUp64_ge (sN * sC * 16)
        rw [mul_eq_of_gt_one hc (hL2 hli).1, mul_eq_of_gt_one hn (hL2 hli).2.2.1]
        have h1 : c * 16 + rem < (c + 1) * 16 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (c + 1) * 16 ≤ sC * 16 := Nat.mul_le_mul_right _ hc
        have h3 : n * (sC * 16) + (c * 16 + rem) < (n + 1) * (sC * 16) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : (n + 1) * (sC * 16) ≤ sN * (sC * 16) := Nat.mul_le_mul_right _ hn
        have h5 : sN * (sC * 16) = sN * sC * 16 := (Nat.mul_assoc ..).symm
        omega
    have hLinePos : 0 < (if p.isL2 then 16 else 64) := by cases p.isL2 <;> decide
    have hNoCoord : ∀ nc, p.coordOf sN sC b ≠ some nc := by
      intro nc hEq
      simp only [PeRedDstPort.coordOf, show ¬(b < p.base) by omega, ↓reduceIte] at hEq
      split at hEq
      · split at hEq
        · rename_i hCond; simp only [beq_iff_eq] at hCond
          have := hExtBnd 0 0 0 hsN hsC hLinePos; omega
        · cases hEq
      · split at hEq
        · split at hEq
          · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            have := div_add_mod_comm (b - p.base) p.cStride
            have := hExtBnd 0 ((b - p.base) / p.cStride) 0 hsN hCond.1 hLinePos; omega
          · cases hEq
        · split at hEq
          · split at hEq
            · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
              have := div_add_mod_comm (b - p.base) p.nStride
              have := hExtBnd ((b - p.base) / p.nStride) 0 0 hCond.1 hsC hLinePos; omega
            · cases hEq
          · split at hEq
            · split at hEq
              · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                have := div_add_mod2 (b - p.base) p.cStride p.nStride
                have := hExtBnd ((b - p.base) % p.cStride / p.nStride) ((b - p.base) / p.cStride) 0
                  hCond.1.1 hCond.1.2 hLinePos; omega
              · cases hEq
            · split at hEq
              · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                have := div_add_mod2 (b - p.base) p.nStride p.cStride
                have := hExtBnd ((b - p.base) / p.nStride) ((b - p.base) % p.nStride / p.cStride) 0
                  hCond.1.1 hCond.1.2 hLinePos; omega
              · cases hEq
    have hNoRow : p.inWrittenRow sN sC b ≠ true := by
      intro hEq
      simp only [PeRedDstPort.inWrittenRow, show ¬(b < p.base) by omega, ↓reduceIte] at hEq
      split at hEq
      · simp only [decide_eq_true_eq] at hEq
        have := hExtBnd 0 0 (b - p.base) hsN hsC (by omega); omega
      · split at hEq
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
          have := div_add_mod_comm (b - p.base) p.cStride
          have := hExtBnd 0 ((b - p.base) / p.cStride) ((b - p.base) % p.cStride) hsN hEq.1 hEq.2; omega
        · split at hEq
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
            have := div_add_mod_comm (b - p.base) p.nStride
            have := hExtBnd ((b - p.base) / p.nStride) 0 ((b - p.base) % p.nStride) hEq.1 hsC hEq.2; omega
          · split at hEq
            · simp only [decide_eq_true_eq] at hEq; omega
            · rename_i hNotL2
              have hli : p.isL2 = false := by cases h : p.isL2 <;> simp_all
              split at hEq
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
                have := div_add_mod2 (b - p.base) p.cStride p.nStride
                have := hExtBnd ((b - p.base) % p.cStride / p.nStride) ((b - p.base) / p.cStride)
                  ((b - p.base) % p.cStride % p.nStride) hEq.1.1 hEq.1.2 (by simpa [hli] using hEq.2)
                omega
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hEq
                have := div_add_mod2 (b - p.base) p.nStride p.cStride
                have := hExtBnd ((b - p.base) / p.nStride) ((b - p.base) % p.nStride / p.cStride)
                  ((b - p.base) % p.nStride % p.cStride) hEq.1.1 hEq.1.2 (by simpa [hli] using hEq.2)
                omega
    exact ⟨by cases h : p.coordOf sN sC b with | none => rfl | some nc => exact absurd h (hNoCoord nc),
           by cases h : p.inWrittenRow sN sC b with | false => rfl | true => exact absurd h hNoRow⟩

private theorem read_writePeRedDstRegion_disjoint (buf : Surface UInt16) {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → PeRedL2Strides p sN sC)
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD (b / 2) none = buf.getD (b / 2) none := by
  have ⟨hCoord, hRow⟩ := peRedDstPort_disjoint_outside hsN hsC hL2 hDisj
  have hMul : 2 * (b / 2) = b := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((p.base + p.extent sN sC) / 2)
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      hMul, hCoord, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem peRed_outChw_disjoint_of_inWrittenRow_false {base oc oh b : Nat}
    (hRow : (MemPort.mk .chw base (oh * 64) 64).inWrittenRow oc oh 1 (oc * oh * 64) b = false) :
    b < base ∨ base + oc * oh * 64 ≤ b := by
  by_cases h1 : b < base
  · exact Or.inl h1
  · right; refine Nat.le_of_not_lt fun h2 => ?_
    unfold MemPort.inWrittenRow at hRow
    have hNotOut : (b < base || b ≥ base + oc * oh * 64) = false := by
      simp [Bool.or_eq_false_iff]; omega
    have hOhPos : 0 < oh := by cases oh with | zero => simp at h2; omega | succ _ => omega
    have hCh : (b - base) / (oh * 64) < oc :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc]; omega)
    have hY : (b - base) % (oh * 64) / 64 < oh :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
    simp [hNotOut, hCh, hY] at hRow
    have : alignUp 2 64 = 64 := by decide
    omega

private theorem peRed_dstExtent_eq {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64)
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w := by
  cases hli : dst.isL2
  · have ⟨hCStr, hNStr, hRegEq⟩ := hDstRegDma hli
    rw [hRegEq]
    unfold PeRedDstPort.extent MemPort.extent
    simp only [hli, Bool.false_eq_true, ↓reduceIte, hOutW, hSurfRow1, hSurfPlane1, hChwExt]
    rw [pred_mul_eq_of_dim_one_or_eq hCStr, pred_mul_eq_of_dim_one_or_eq hNStr,
      hsN, hsC, hOutC, hOutH]
    cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutDmaStride, hSurfRow1, hSurfPlane1]
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
        have := grid_extent_64 (by omega : 0 < 1) hInPos.2.1; omega
      · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte]
        rw [hOutH]; simp only [peReduceAxes, show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte]
        exact grid_extent_64 hInPos.1 hInPos.2.1
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one, hOutH, peReduceAxes, Nat.one_mul]
      have := grid_extent_64 hInPos.1 (by omega : 0 < 1); omega
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      have := grid_extent_64 (by omega : 0 < 1) hInPos.2.1; omega
    · split <;> simp
  · rw [hDstRegL2 hli]
    unfold PeRedDstPort.extent MemPort.extent
    simp only [hli, ↓reduceIte]
    have hProd : sN * sC = outDims.h * outDims.c := by
      rw [hsN, hsC, hOutC, hOutH]; unfold peReduceAxes
      cases rc <;> cases rh
      · by_cases hc1 : inDims.c = 1 <;> simp [hc1]
      · simp
      · simp [Nat.mul_comm]
      · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
    rw [← Nat.mul_assoc, hProd, Nat.mul_assoc]

private theorem peRed_srcOffset_match {inDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {src : PeRedSrcPort} {srcReg : MemRegion}
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hsH : sH = (peReduceAxes inDims.c inDims.h rc rh).sH)
    (hsD : sD = (peReduceAxes inDims.c inDims.h rc rh).sD)
    (hSrcBase : src.base = srcReg.port.base)
    (hSrcN : sN = 1 ∨ src.nStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axN)
    (hSrcC : sC = 1 ∨ src.cStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axC)
    (hSrcH : sH = 1 ∨ src.hStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axH)
    (hSrcD : sD = 1 ∨ src.dStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axD) :
    ∀ n < sN, ∀ c < sC, ∀ h < sH, ∀ d < sD, ∀ x < inDims.w,
      let (lC, lH) := peRedHwToIn inDims.c inDims.h rc rh n c h d
      lC < inDims.c ∧ lH < inDims.h ∧ src.offset n c h d x = srcReg.port.offset lC lH x := by
  intro n hn c hc h hh d hd x _
  have hPortOff : ∀ lC lH, srcReg.port.offset lC lH x =
      srcReg.port.base + lC * srcReg.port.chanStride + lH * srcReg.port.rowStride + 2 * x := by
    intro lC lH; unfold MemPort.offset; cases srcReg.port.layout <;> dsimp only <;> omega
  dsimp only [PeRedSrcPort.offset]
  rw [hSrcBase, mul_eq_of_dim_one_or_eq hn hSrcN, mul_eq_of_dim_one_or_eq hc hSrcC,
    mul_eq_of_dim_one_or_eq hh hSrcH, mul_eq_of_dim_one_or_eq hd hSrcD]
  rw [hsN] at hn; rw [hsC] at hc; rw [hsH] at hh; rw [hsD] at hd
  cases rc <;> cases rh <;> simp only [peReduceAxes, peRedHwToIn, peRedAxisStride] at hn hc hh hd ⊢
  · by_cases hc1 : inDims.c = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hn hc hh hd ⊢
      rw [hPortOff]; refine ⟨by omega, hc, by simp⟩
    · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hn hc hh hd ⊢
      rw [hPortOff]; refine ⟨hc, hn, by omega⟩
  · rw [hPortOff]; refine ⟨hc, hh, by omega⟩
  · rw [hPortOff]; refine ⟨hh, hc, by omega⟩
  · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hn hc hh hd ⊢
    · rw [hPortOff]; refine ⟨hh, hd, by omega⟩
    · rw [hPortOff]; refine ⟨hd, hh, by omega⟩

private theorem peRed_outMap {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hDstL2P : dst.isL2 = true → dst.target = .l2 ∧ PeRedL2Strides dst sN sC)
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      n < sN ∧ c < sC ∧ dstReg.port.offset ch.val r.val col.val = dst.offset n c ∧
      (∀ h < sH, ∀ d < sD,
        peRedHwToIn inDims.c inDims.h rc rh n c h d =
          match rc, rh with
          | false, false => (ch.val, r.val)
          | false, true => (ch.val, h)
          | true, false => (h, r.val)
          | true, true => if inDims.c > inDims.h then (h, d) else (d, h)) := by
  intro ch r col
  have hcol0 : col.val = 0 := by have := col.isLt; omega
  have hchLt : ch.val < (peReduceAxes inDims.c inDims.h rc rh).outC := hOutC ▸ ch.isLt
  have hrLt : r.val < (peReduceAxes inDims.c inDims.h rc rh).outH := hOutH ▸ r.isLt
  have hnLt : (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1 < sN := by
    rw [hsN]; cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutToHW] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hrLt ⊢ <;> omega
    · simp
    · simp
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
  have hcLt : (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 < sC := by
    rw [hsC]; cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutToHW] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hchLt hrLt ⊢ <;> omega
    · exact hchLt
    · exact hrLt
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
  have hOffEq : dstReg.port.offset ch.val r.val col.val =
      dst.offset (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1
        (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 := by
    cases hli : dst.isL2
    · have ⟨hCStr, hNStr, hRegEq⟩ := hDstRegDma hli
      rw [hRegEq]
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero,
        hSurfRow1, hSurfPlane1]
      rw [mul_eq_of_dim_one_or_eq hcLt hCStr, mul_eq_of_dim_one_or_eq hnLt hNStr]
      cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes, peRedOutDmaStride,
        hSurfRow1, hSurfPlane1] at hchLt hrLt ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt ⊢
          have : ch.val = 0 := by omega
          simp [this]
        · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt ⊢
          omega
      · have : r.val = 0 := by omega
        simp [this]
      · have : ch.val = 0 := by omega
        simp [this]
      · have hch0 : ch.val = 0 := by split at hchLt <;> simp at hchLt <;> omega
        have hr0 : r.val = 0 := by split at hrLt <;> simp at hrLt <;> omega
        simp [hch0, hr0]
    · have ⟨_, hC1, _, hN1, _⟩ := hDstL2P hli
      rw [hDstRegL2 hli]
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero]
      rw [mul_eq_of_gt_one hcLt hC1, mul_eq_of_gt_one hnLt hN1, hsC,
        show outDims.c * 16 = (peReduceAxes inDims.c inDims.h rc rh).outC * 16 by rw [hOutC]]
      cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes] at hchLt hrLt ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt ⊢
          have : ch.val = 0 := by omega
          simp [this]
        · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt ⊢
          omega
      · have : r.val = 0 := by omega
        simp [this]
      · have : ch.val = 0 := by omega
        simp [this]
      · have hch0 : ch.val = 0 := by split at hchLt <;> simp at hchLt <;> omega
        have hr0 : r.val = 0 := by split at hrLt <;> simp at hrLt <;> omega
        simp [hch0, hr0]
  refine ⟨hnLt, hcLt, hOffEq, fun h _ d _ => ?_⟩
  cases rc <;> cases rh <;> simp only [peRedHwToIn, peReduceAxes] at hchLt hrLt ⊢
  by_cases hc1 : inDims.c = 1
  · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt ⊢
    have : ch.val = 0 := by omega
    rw [this]
  · simp [show (inDims.c == 1) = false by simp [hc1]]

private theorem peRed_writeStep
    {out0 : ValidatedSurface} {outDims : TensorDims} {sN sC : Nat}
    {dst : PeRedDstPort} {dstReg : MemRegion} {st : ProgState}
    {valFn : Nat → Nat → Option UInt16} {outT : Tensor UInt16 outDims}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64)
    (hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w)
    (hDstTgtEq : dstReg.target = dst.target)
    (hDstRegDma : dst.isL2 = false →
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } })
    (hDstL2Tgt : dst.isL2 = true → dst.target = .l2)
    (hDstDmaNoIn : dst.isL2 = false → ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hDstL2Str : dst.isL2 = true → PeRedL2Strides dst sN sC)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col))
    (hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) :
    ∃ st', st.writePeRedBuf dst sN sC valFn = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  rcases hOuts with ⟨y0, hy0⟩
  cases ht : dst.target with
  | inputSurf a sp =>
    cases hli : dst.isL2
    · exact absurd ht (hDstDmaNoIn hli a sp)
    · exact absurd ((hDstL2Tgt hli).symm.trans ht) (by simp)
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    have hIsL2F : dst.isL2 = false := by
      cases hli : dst.isL2
      · rfl
      · exact absurd ((hDstL2Tgt hli).symm.trans ht) (by simp)
    let y' := writePeRedDstRegion y0 dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    have hTgtEq : dstReg.target = .outputSurf out0.sect.addr sp := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht, hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd hTgtEq (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRow => by
        have hy1' : y0 = y1 := by rw [hy0] at hy1; simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        have hRegEq := hDstRegDma hIsL2F
        have hExtVal : (MemPort.mk .chw dst.base (outDims.h * 64) 64).extent outDims.c outDims.h 1 =
            outDims.c * outDims.h * 64 := hChwExt
        rw [hRegEq, hSurfRow1, hSurfPlane1, hOutW, hExtVal] at hRow
        have hDisjB := peRed_outChw_disjoint_of_inWrittenRow_false hRow
        have hExt2 : dst.extent sN sC = outDims.c * outDims.h * 64 := by
          rw [hExtEq, hRegEq, hSurfRow1, hSurfPlane1, hOutW]; exact hExtVal
        rw [← hExt2] at hDisjB
        exact read_writePeRedDstRegion_disjoint y0 hsN hsC hDstL2Str hbEv hDisjB valFn⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | outputSurf a2 sp2 =>
      simp only [ProgState.readBuf, hlt, hy0] at hRead
      by_cases ha : out0.sect.addr == a2
      · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
        simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        simp only [regionDisjointFromWrite, hTgtEq, hlt, targetsAlias, beq_self_eq_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'], hPresDisj y0 liveReg liveD liveT hLiveV hDisj hMatch⟩
      · simp [ha] at hRead
    | _ => exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
  | l2 =>
    let l2' := writePeRedDstRegion st.l2 dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with l2 := l2' }
    have hTgtEq : dstReg.target = .l2 := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨l2', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.l2⟩,
      ⟨rfl, fun _ => rfl, fun _ _ hy1 hy2 _ _ _ _ => by cases hy1.symm.trans hy2; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      simp only [regionDisjointFromWrite, hTgtEq, hlt, targetsAlias, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨l2', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.l2 liveReg liveD liveT hLiveV hDisj hMatch⟩
    | _ => exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
  | scratch sz =>
    let sc' := writePeRedDstRegion st.scratch dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with scratch := sc' }
    have hTgtEq : dstReg.target = .scratch sz := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun _ _ hy1 hy2 _ _ _ _ => by cases hy1.symm.trans hy2; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | scratch _ =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      simp only [regionDisjointFromWrite, hTgtEq, hlt, targetsAlias, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.scratch liveReg liveD liveT hLiveV hDisj hMatch⟩
    | _ => exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩

private theorem checkDisabledSrc2_ok {ws : Array DecodedWrite} (h : checkDisabledSrc2 ws = .ok ())
    {s2 : DecodedWrite} (hs2 : ws.find? (·.byteAddr == regSrc2Cfg) = some s2) :
    s2.value = src2CfgValue := by
  unfold checkDisabledSrc2 at h; simp only [hs2] at h; exact beq_iff_eq.mp (guardOk_ok_dag h)

theorem validateDagPeReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {rc rh : Bool} {kind : PeReduceKind}
    {srcReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPeReduce info out0 taskId ws inDims outDims rc rh kind srcReg =
      .ok (dstReg, stages)) :
    let outT := peReduceEvalTensor inDims outDims rc rh kind t
    RegionValid dstReg outDims ∧
    ∃ st', Machine.stepPeReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagPeReduce at hVal
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨sN, sC, sH, sD, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hDimsEq, hVal1⟩ := except_bind_ok_dag hVal
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨⟨⟨hsN, hsC⟩, hsH⟩, hsD⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  obtain ⟨tgtCfg, hTgtReg, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hTgt0, hVal1⟩ := except_bind_ok_dag hVal1; have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0)
  obtain ⟨peComW, hPeComReg, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨mode, hModeDec, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hModeEq, hVal1⟩ := except_bind_ok_dag hVal1; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  obtain ⟨th, hTh, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨peK, hPeTile, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hSrc2, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨dKind, hKindDec, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hKindEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hKindEq : dKind = kind := peReduceKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  obtain ⟨src, hDecSrc, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hSrcMatch, hVal2⟩ := except_bind_ok_dag hVal2; have hSrcMatch := guardOk_ok_dag hSrcMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
  rcases hSrcMatch with ⟨⟨⟨⟨⟨⟨hSrcTgt, hSrcBase⟩, _⟩, hSrcN⟩, hSrcC⟩, hSrcH⟩, hSrcD⟩
  have hSrcTgtEq : src.target = srcReg.target := memTarget_eq_of_beq hSrcTgt
  obtain ⟨dst, hDecDst, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hOutMatch, hVal2⟩ := except_bind_ok_dag hVal2; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨dstReg0, hDstRegMake, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hOvlGuard, hVal2⟩ := except_bind_ok_dag hVal2; have hOvlGuard := guardOk_ok_dag hOvlGuard
  obtain ⟨srcStage?, hDecSrcSt, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨dstStage?, hDecDstSt, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨hDstRegEq, rfl⟩; subst dstReg0
  obtain ⟨hBase64, hDstL2P, hDstDmaP⟩ := decodePeRedDstPort_props hDecDst
  have hDstRegInfo :
      dstReg.target = dst.target ∧ dstReg.port.base = dst.base ∧
      (dst.isL2 = true → dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } }) ∧
      (dst.isL2 = false →
        (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
        (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
        dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) := by
    unfold validatePeRedDstReg at hDstRegMake
    cases hli : dst.isL2 with
    | false =>
      simp only [hli, Bool.false_eq_true, ↓reduceIte] at hDstRegMake
      obtain ⟨_, hStrG, hPureD⟩ := except_bind_ok_dag hDstRegMake
      have hStrG := guardOk_ok_dag hStrG
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStrG
      simp only [pure, Except.pure, Except.ok.injEq] at hPureD; subst hPureD
      exact ⟨rfl, rfl, (fun hc => by cases hc), fun _ => ⟨hStrG.1, hStrG.2, rfl⟩⟩
    | true =>
      simp only [hli, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDstRegMake; subst hDstRegMake
      exact ⟨(hDstL2P hli).1.symm, rfl, (fun _ => rfl), fun hc => by cases hc⟩
  have hsPos : 0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD := by
    rw [hsN, hsC, hsH, hsD]; unfold peReduceAxes
    cases rc <;> cases rh <;> dsimp only
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] <;> omega
    · omega
    · omega
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt] <;> omega
  have hSurfRow1 : surfRow outDims = 64 := by unfold surfRow; rw [hOutW]; decide
  have hSurfPlane1 : surfPlane outDims = outDims.h * 64 := by unfold surfPlane; rw [hSurfRow1]
  have hDstV : RegionValid dstReg outDims := by
    refine ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ?_⟩
    cases hli : dst.isL2
    · rw [(hDstRegInfo.2.2.2 hli).2.2]
      unfold memPortStridesOk; dsimp only; rw [hSurfRow1, hSurfPlane1, hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
    · rw [hDstRegInfo.2.2.1 hli]
      unfold memPortStridesOk; dsimp only; rw [hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
  have hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64 := by
    have hSum := grid_extent_64 hOutPos.1 hOutPos.2.1
    have hLe := alignUp64_le_of_le_dvd (show 2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) ≤
      outDims.c * outDims.h * 64 by omega) (by omega)
    have hGe := alignUp64_ge (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    have hDvd := alignUp64_dvd (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    omega
  have hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w :=
    peRed_dstExtent_eq hInPos hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1 hChwExt
      hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgtEq ▸ hReadSrc0
  have hSrcOffset :=
    peRed_srcOffset_match hsN hsC hsH hsD hSrcBase hSrcN hSrcC hSrcH hSrcD
  have hAllRead : (List.range sN).all (fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range inDims.w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro n hn c hc h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset n hn c hc h hh d hd x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩]; rfl
  have hOutMap :=
    peRed_outMap (sH := sH) (sD := sD) hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1
      hDstL2P hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  let valFn (n c : Nat) : Option UInt16 :=
    some (evalPeReduceCell sH sD inDims.w kind fun h d x => (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000)
  have hValMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      valFn n c = some (outT ch r col) := by
    intro ch r col
    have ⟨hn, hc, _, hCoordEq⟩ := hOutMap ch r col
    let nc := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
    dsimp only [valFn, outT, peReduceEvalTensor]
    rw [hsH, hsD]; apply congrArg some; apply evalPeReduceCell_congr
    intro h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset nc.1 hn nc.2 hc h (hsH ▸ hh) d (hsD ▸ hd) x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩, Option.getD_some]
    have hCEq := hCoordEq h (hsH ▸ hh) d (hsD ▸ hd)
    have hL1 := congrArg Prod.fst hCEq
    have hL2 := congrArg Prod.snd hCEq
    cases rc <;> cases rh <;> dsimp only [nc, peRedOutToHW] at hL1 hL2 hlC hlH ⊢
    all_goals try (split at hL1 hL2 ⊢)
    all_goals
      rw [dite_eq_left_of_eq_true (eq_true ⟨hL1 ▸ hlC, hL2 ▸ hlH, hx⟩)]
      try (congr 1 <;> (apply Fin.ext; first | exact hL1 | exact hL2 | rfl))
  have hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := by
    intro buf ch r col
    have ⟨hn, hc, hOff, _⟩ := hOutMap ch r col
    have hEv := memPort_offset_even hDstV.2.2.2 ch.val r.val col.val
    have hBe := memPort_base_ext_even hDstV.2.2.2
    have ⟨_, hLt⟩ := memPort_offset_bounds hDstV.2.2.2 ch.isLt r.isLt col.isLt
    have hIdxLt : dstReg.port.offset ch.val r.val col.val / 2 < max buf.size ((dst.base + dst.extent sN sC) / 2) := by
      rw [hExtEq, ← hDstRegInfo.2.1]; omega
    have hMul : 2 * (dstReg.port.offset ch.val r.val col.val / 2) = dstReg.port.offset ch.val r.val col.val := by omega
    rw [Array.getD_eq_getD_getElem?, writePeRedDstRegion, Array.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true hIdxLt)]
    simp only [Option.getD_some]
    rw [hMul, hOff, peRedDstPort_coordOf_offset (fun h => (hDstL2P h).2) (fun h => (hDstDmaP h).2) hn hc]
    exact hValMatch ch r col
  have hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hRange hM ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent sN sC ≤ liveReg.port.offset ch.val r.val col.val := by
      rw [hExtEq, ← hDstRegInfo.2.1]; omega
    rw [read_writePeRedDstRegion_disjoint buf hsPos.1 hsPos.2.1 (fun h => (hDstL2P h).2) hbEv hDisjB valFn]
    exact hM ch r col
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    peRed_writeStep hsPos.1 hsPos.2.1 hOutW hSurfRow1 hSurfPlane1 hChwExt hExtEq
      hDstRegInfo.1 (fun h => (hDstRegInfo.2.2.2 h).2.2) (fun h => (hDstL2P h).1)
      (fun h => (hDstDmaP h).1) (fun h => (hDstL2P h).2) hOuts hOutMatch hReadSame hPresDisj
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dstReg.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dstReg.port.base, hi := dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstTgtL2 : dst.target = .l2 := hDstRegInfo.1.symm.trans hL2
    have hDstNone : dstStage? = none := by
      unfold decodePeRedDstStage at hDecDstSt
      simp only [hDstTgtL2, pure, Except.pure, Except.ok.injEq] at hDecDstSt; exact hDecDstSt.symm
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [hDstRegInfo.2.1, ← hExtEq]
      simp only [hss, hDstTgtL2, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepPeReduce
    dsimp only [valFn] at hWb
    have hOvlStep : ∀ {e k : Except String ProgState},
        (if memTargetsAlias src.target dst.target = true then
          if (!(decide (dst.base + dst.extent sN sC ≤ src.base) ||
                decide (src.base + src.extent sN sC sH sD inDims.w ≤ dst.base))) = true then e else k
        else k) = k := by
      intro e k
      by_cases hAl : memTargetsAlias src.target dst.target = true
      · simp only [hAl, Bool.not_true, Bool.false_or] at hOvlGuard; simp [hAl, hOvlGuard]
      · simp [hAl]
    unfold decodePeRedDstStage at hDecDstSt
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;>
      (simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hTh, hPeTile,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
       try simp only [checkDisabledSrc2_ok hSrc2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
       simp only [hKindDec, hDecSrc, hDecDst, hOvlStep, hDecSrcSt]
       cases hdt : dst.target with
       | l2 =>
         simp only [hdt, pure, Except.pure, Except.ok.injEq] at hDecDstSt
         subst hDecDstSt; simp only [hdt] at hL2Ok
         simp only [hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
           pure, Except.pure, hWb, stages']
         cases hst : src.target <;> (simp only [hst] at hL2Ok ⊢; rw [hL2Ok])
       | inputSurf _ _ | outputSurf _ _ | scratch _ =>
         simp only [hdt] at hDecDstSt hL2Ok
         obtain ⟨loW, hLo, hR1⟩ := except_bind_ok_dag hDecDstSt
         simp only [Functor.map, Except.map] at hR1
         cases hChk : checkStageRange loW.toNat 2048 "result port" with
         | error _ => rw [hChk] at hR1; cases hR1
         | ok r =>
           rw [hChk] at hR1; cases hR1
           simp only [hLo, hChk, Functor.map, Except.map, hReadSrc, hAllRead,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hWb, stages']
           cases hst : src.target <;> (simp only [hst] at hL2Ok ⊢; rw [hL2Ok]))
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagNeChannelReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kind : NeChannelReduceKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeChannelReduce info out0 taskId ws inDims outDims kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c kind readIn r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeChannelReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro readIn outT
  unfold validateDagNeChannelReduce at hVal
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, h, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hDimsEq, hVal1⟩ := except_bind_ok_dag hVal
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  obtain ⟨tgtCfg, hTgtReg, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hTgtEq, hVal1⟩ := except_bind_ok_dag hVal1; have hTgtEq := beq_iff_eq.mp (guardOk_ok_dag hTgtEq)
  obtain ⟨dwW, hDwReg, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨chanCount, hChanDec, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hChanEq, hVal1⟩ := except_bind_ok_dag hVal1; have hChanEq := beq_iff_eq.mp (guardOk_ok_dag hChanEq)
  obtain ⟨neComW, hNeComReg, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨nKind, hKindDec, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨wide3x3, hWideDec, hVal1⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hNcOk, hVal2⟩ := except_bind_ok_dag hVal1
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨neTileW, hNeTileReg, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨ocg, hOcgDec, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hOcg3, hVal2⟩ := except_bind_ok_dag hVal2; have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  obtain ⟨th, hTh, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hSrc2, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨dKind, hKindDec2, hVal2⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hKindEq, hVal3⟩ := except_bind_ok_dag hVal2
  have hKindEq : dKind = kind := neChannelReduceKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  obtain ⟨src, hDecSrc, hVal3⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hSrcEq, hVal3⟩ := except_bind_ok_dag hVal3; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal3⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hOutMatch, hVal3⟩ := except_bind_ok_dag hVal3; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal3⟩ := except_bind_ok_dag hVal3
  obtain ⟨srcStage?, hDecSrcSt, hVal3⟩ := except_bind_ok_dag hVal3
  obtain ⟨dstStage?, hDecDstSt, hVal3⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal3
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, by rw [hOutC, hOutH, hOutW]; exact hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := (memRegionEquiv_elim hSrcEq).1 ▸ hReadSrc0
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < inDims.h) (x : Nat) (hx : x < inDims.w),
      srcBuf.getD (src.port.offset ch y x / 2) none = some (t ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := inDims) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
  have hAllRead : Machine.allCoords inDims.c inDims.h inDims.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hSrcElem ch hch y hy x hx]; rfl
  let valFn (_ oy ox : Nat) : Option UInt16 :=
    some (evalNeChannelReducePixel inDims.c kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox)
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      valFn ch.val oy.val ox.val = some (outT ch oy ox) := fun ch oy ox => by
    dsimp only [valFn]; congr 1; apply evalNeChannelReducePixel_congr; intro c hc
    have hyIn : oy.val < inDims.h := hOutH ▸ oy.isLt
    have hxIn : ox.val < inDims.w := hOutW ▸ ox.isLt
    rw [hSrcElem c hc oy.val hyIn ox.val hxIn]; simp [readIn, hc, hyIn, hxIn]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV hNotIn hOutMatch outT valFn hPixelEq
  have hWb' : st.writeBuf dst.target dst.port 1 inDims.h inDims.w valFn = .ok st' := by
    rw [← hOutC, ← hOutH, ← hOutW]; exact hWb
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2; subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c inDims.h inDims.w dst 1 inDims.h inDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c inDims.h inDims.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok; rw [hOutC, hOutH, hOutW]
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent 1 inDims.h inDims.w)) true ∈
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeChannelReduce
    dsimp only [valFn] at hWb'
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;>
      (try simp only [checkDisabledSrc2_ok hSrc2 hs2]
       simp only [hKnown, hDims, hTgtReg, hTgtEq, hDwReg, hChanDec, hChanEq, hNeComReg, hKindDec, hWideDec,
         hNeTileReg, hOcgDec, hOcg3, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt,
         hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true,
         ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb', stages'])
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

end Vane.Proofs
