module

public import Vane.Backend.ValidateWStripDag
public import Vane.Spec.CoreFp16Sem
public import Vane.Proofs.BackendDag.Core
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendNeAct

public section

/-!
# Verified W/Sequence-Strip (`stripAxis == 3`) Multi-Output DAG Soundness Proof

Proves:
1. Non-NaN `neNorm` invariance (`neNorm_eq_of_not_nan`, `evalDagUnaryOp_neNorm`,
   `peF16Binary_neNorm_left`, `peF16Binary_neNorm_right`, `macProd_neNorm`,
   `evalDagNodes_wStrip_neNorm`): for every non-NaN fp16 input, `w_slice`'s `neNorm`
   normalization produces the exact same output tensor across all W-strip-eligible
   `DagAneNode`s (`unary`, non-broadcast `binary`, dense `1x1` `s=(1,1)` `pad=(0,0)` `neConv`).
2. Pointwise W-strip evaluation equivalence (`evalDagNodes_stripNodeW`).
3. `outputWStripSurfRegionAt` column-band & packed-slot disjointness preservation under
   `memRegionEquiv` (`outputWStrip_outside_slot`, `outputWStrip_outside_col`).
4. Strip-level and full-program soundness:
   - `validateWSliceTasks_sound`
   - `validateWStitchTasks_sound`
   - `validateWStripLoop_sound`
   - `validateWStripDagHwx_sound`
   - `validateWStripDagHwx_strict_extract`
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
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateWStripDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. Small `Except` / `forIn` / Arithmetic Helpers
-- ============================================================================

private theorem ex_bind_ws {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ws {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_ws {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem ex_bind_guard_ws {α : Type} {c : Bool} {msg : String}
    {f : Unit → Except String α} {a : α}
    (h : (guardOk c msg >>= f) = .ok a) : c = true ∧ f () = .ok a := by
  obtain ⟨_, hg, hf⟩ := ex_bind_ws h; exact ⟨guardOk_ws hg, hf⟩

private theorem ex_bind_some_ws {α β : Type} {o : Option α} {msg : String}
    {f : α → Except String β} {b : β}
    (h : (requireSome o msg >>= f) = .ok b) : ∃ a, o = some a ∧ f a = .ok b := by
  obtain ⟨a, hs, hf⟩ := ex_bind_ws h; exact ⟨a, requireSome_ws hs, hf⟩

private theorem forIn_list_do_ws {α : Type} {f : α → Except String Unit} :
    ∀ {l : List α},
      forIn (m := Except String) l () (fun x _ => f x >>= fun _ => pure (.yield ())) = .ok () →
      ∀ x ∈ l, f x = .ok ()
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨_, hFa, hRest⟩ := ex_bind_ws h
    obtain ⟨_, h1, h2⟩ := ex_bind_ws hFa
    cases h2
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h1
    · exact forIn_list_do_ws hRest x hm'

private theorem ceilDiv_mul_ge_ws {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  simp only [show (b == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm b] at hdm; omega

private theorem stripOutBand_lt_full_ws {wFull stripW s : Nat} (hb : 0 < stripW)
    (hs : s < ceilDiv wFull stripW) : s * stripW < wFull := by
  unfold ceilDiv at hs
  simp only [show (stripW == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at hs
  have h2 : (s + 1) * stripW ≤ (wFull + stripW - 1) / stripW * stripW :=
    Nat.mul_le_mul_right stripW hs
  have h3 := Nat.div_add_mod (wFull + stripW - 1) stripW
  rw [Nat.mul_comm stripW] at h3; rw [Nat.add_mul, Nat.one_mul] at h2; omega

private theorem surfOffset_even_ws (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  have hRow : surfRow d % 2 = 0 := by have := alignUp64_dvd (2 * d.w); unfold surfRow; omega
  have hPlane : surfPlane d % 2 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hRow]; simp
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hPlane]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hRow]; simp
  omega

private theorem alignUp64_add_mul64 (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  have hMod : (a + b) % 64 = b % 64 := by omega
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hMod]
  split <;> omega

private theorem alignUp64_of_dvd (a : Nat) (ha : a % 64 = 0) : alignUp a 64 = a := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, ha,
    beq_self_eq_true, ↓reduceIte]

private theorem alignUp64_mono {a b : Nat} (hle : a ≤ b) : alignUp a 64 ≤ alignUp b 64 :=
  alignUp64_le_of_le_dvd (Nat.le_trans hle (alignUp64_ge b)) (alignUp64_dvd b)

private theorem mul_sub_one_add {a b : Nat} (ha : 0 < a) : (a - 1) * b + b = a * b := by
  have h : (a - 1 + 1) * b = (a - 1) * b + b := by rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.sub_add_cancel ha] at h; exact h.symm

-- ============================================================================
-- 2. `packedOutOffset` Arithmetic & Disjointness Lemmas
-- ============================================================================

theorem packedOutOffset_go_shift (outs : Array DagAneOutput) (oi : Nat) :
    ∀ (rem j acc : Nat), rem = min oi outs.size - j →
      packedOutOffset.go outs oi j acc = acc + packedOutOffset.go outs oi j 0
  | 0, j, acc, hrem => by
    unfold packedOutOffset.go; simp [show ¬ j < min oi outs.size by omega]
  | r + 1, j, acc, hrem => by
    unfold packedOutOffset.go
    simp only [show j < min oi outs.size by omega, ↓reduceDIte]
    rw [packedOutOffset_go_shift outs oi r (j + 1) (acc + surfSpan outs[j].dims) (by omega),
        packedOutOffset_go_shift outs oi r (j + 1) (0 + surfSpan outs[j].dims) (by omega)]
    omega

theorem packedOutOffset_succ {outs : Array DagAneOutput} {oi : Nat} (hoi : oi < outs.size) :
    packedOutOffset outs (oi + 1) = packedOutOffset outs oi + surfSpan outs[oi].dims := by
  have hGo : ∀ (rem j : Nat), rem = oi - j → j ≤ oi →
      packedOutOffset.go outs (oi + 1) j 0 = packedOutOffset.go outs oi j 0 + surfSpan outs[oi].dims := by
    intro rem; induction rem with
    | zero =>
      intro j hrem hj; obtain rfl : j = oi := by omega
      conv => lhs; unfold packedOutOffset.go
      simp only [show j < min (j + 1) outs.size by omega, ↓reduceDIte]
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [show ¬(j + 1 < min (j + 1) outs.size) by omega, show ¬(j < min j outs.size) by omega, ↓reduceDIte]
    | succ r ih =>
      intro j hrem hj
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [show j < min (oi + 1) outs.size by omega, show j < min oi outs.size by omega, ↓reduceDIte]
      rw [packedOutOffset_go_shift outs (oi + 1) (min (oi + 1) outs.size - (j + 1)) (j + 1) _ rfl,
          packedOutOffset_go_shift outs oi (min oi outs.size - (j + 1)) (j + 1) _ rfl,
          ih (j + 1) (by omega) (by omega)]
      omega
  exact hGo oi 0 (by omega) (Nat.zero_le _)

theorem packedOutOffset_mono {outs : Array DagAneOutput} {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ outs.size) :
    packedOutOffset outs a ≤ packedOutOffset outs b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega) (by omega); rw [packedOutOffset_succ (by omega)]; omega

theorem packedOutOffset_slot_le {outs : Array DagAneOutput} {oj oi : Nat}
    (hlt : oj < oi) (hoi : oi ≤ outs.size) :
    packedOutOffset outs oj + surfSpan (outs[oj]'(by omega)).dims ≤ packedOutOffset outs oi := by
  rw [← packedOutOffset_succ (by omega)]
  exact packedOutOffset_mono (by omega) hoi

theorem surfOffset_lt_surfSpan {d : TensorDims} {ch r col : Nat}
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w) :
    surfOffset d ch r col < surfSpan d := by
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hrcLt : r * surfRow d + 2 * col < surfPlane d := by
    have h1 : (r + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at h1; unfold surfPlane; omega
  have h2 : (ch + 1) * surfPlane d ≤ d.c * surfPlane d := Nat.mul_le_mul_right _ hch
  rw [Nat.add_mul, Nat.one_mul] at h2; unfold surfOffset surfSpan; omega

-- ============================================================================
-- 3. Non-NaN `neNorm` Invariance Across All W-Strip-Eligible Ops
-- ============================================================================

private theorem uint16_and_fc00_eq_of_low10_zero {u : UInt16} (h : (u &&& 0x03ff) = 0) :
    u &&& 0xfc00 = u := by
  apply UInt16.eq_of_toBitVec_eq
  have hbv : u.toBitVec &&& (0x03ff : BitVec 16) = (0 : BitVec 16) := by
    simpa using congrArg UInt16.toBitVec h
  calc
    (u &&& 0xfc00).toBitVec = (u.toBitVec &&& (0xfc00 : BitVec 16)) ||| (0 : BitVec 16) := by simp
    _ = u.toBitVec &&& ((0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16)) := by
      rw [← hbv, ← BitVec.and_or_distrib_left]
    _ = u.toBitVec := by rw [show (0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16) = BitVec.allOnes 16 from rfl, BitVec.and_allOnes]

/-- For every non-NaN fp16 word `u`, `neNorm u` only maps `-0.0` (`0x8000`) to `+0.0` (`0x0000`)
    and leaves every other bit pattern untouched. -/
theorem neNorm_eq_of_not_nan {u : UInt16} (h : isF16NaN u = false) :
    neNorm u = if u == 0x8000 then 0x0000 else u := by
  unfold neNorm
  by_cases hNeg0 : (u == 0x8000) = true
  · simp [hNeg0]
  · simp only [hNeg0]
    by_cases hExp : ((u &&& 0x7c00) == 0x7c00) = true
    · simp only [hExp, ↓reduceIte]
      unfold isF16NaN at h
      simp only [hExp, Bool.true_and, bne_eq_false_iff_eq] at h
      exact uint16_and_fc00_eq_of_low10_zero h
    · simp [hExp]

private theorem neNorm_congr_of_neg0 {α : Type} (f : UInt16 → α) {u : UInt16}
    (h : isF16NaN u = false) (h0 : f 0x0000 = f 0x8000) : f (neNorm u) = f u := by
  rw [neNorm_eq_of_not_nan h]
  split
  · rename_i heq; rw [beq_iff_eq.mp heq]; exact h0
  · rfl

private theorem f16Exact_sigAt_zero (neg : Bool) (e e' : Int) :
    F16Exact.sigAt ⟨neg, 0, e⟩ e' = 0 := by simp [F16Exact.sigAt]

private theorem f16Exact_round16_zero (neg : Bool) (e : Int) :
    F16Exact.round16 ⟨neg, 0, e⟩ = 0 := by simp [F16Exact.round16]

private theorem f16Exact_add_zero_left (neg1 neg2 : Bool) (e : Int) (b : F16Exact) :
    F16Exact.add ⟨neg1, 0, e⟩ b = F16Exact.add ⟨neg2, 0, e⟩ b := by
  simp [F16Exact.add, f16Exact_sigAt_zero]

private theorem f16Exact_add_zero_right (a : F16Exact) (neg1 neg2 : Bool) (e : Int) :
    F16Exact.add a ⟨neg1, 0, e⟩ = F16Exact.add a ⟨neg2, 0, e⟩ := by
  simp [F16Exact.add, f16Exact_sigAt_zero]

private theorem f16Exact_le_zero_left (neg1 neg2 : Bool) (e : Int) (b : F16Exact) :
    F16Exact.le ⟨neg1, 0, e⟩ b = F16Exact.le ⟨neg2, 0, e⟩ b := by
  simp [F16Exact.le, f16Exact_sigAt_zero]

private theorem f16Exact_le_zero_right (a : F16Exact) (neg1 neg2 : Bool) (e : Int) :
    F16Exact.le a ⟨neg1, 0, e⟩ = F16Exact.le a ⟨neg2, 0, e⟩ := by
  simp [F16Exact.le, f16Exact_sigAt_zero]

private theorem f16Exact_round16_chainApply_zero (inScale bias scale : Option F16Exact)
    (neg1 neg2 : Bool) (e : Int) :
    F16Exact.round16 (chainApply inScale bias scale ⟨neg1, 0, e⟩) =
      F16Exact.round16 (chainApply inScale bias scale ⟨neg2, 0, e⟩) := by
  have hMul0 : ∀ (n : Bool) (e0 : Int) (k : F16Exact),
      PeScalar.step (PeScalar.mul (⟨n, 0, e0⟩ : F16Exact) k) = ⟨n != k.neg, 0, e0 + k.exp⟩ := by
    intro n e0 k; change F16Exact.round11 ⟨n != k.neg, 0 * k.mag, e0 + k.exp⟩ = _
    simp [F16Exact.round11]
  have hTail : ∀ (n1 n2 : Bool) (e0 : Int),
      F16Exact.round16 (chainApply none bias scale ⟨n1, 0, e0⟩) =
        F16Exact.round16 (chainApply none bias scale ⟨n2, 0, e0⟩) := by
    intro n1 n2 e0; unfold chainApply
    cases bias with
    | some bk =>
      dsimp only; rw [show PeScalar.add (⟨n1, 0, e0⟩ : F16Exact) bk = PeScalar.add ⟨n2, 0, e0⟩ bk from
        f16Exact_add_zero_left n1 n2 e0 bk]
    | none =>
      cases scale with
      | none => dsimp only [PeScalar.roundOut]; rw [f16Exact_round16_zero, f16Exact_round16_zero]
      | some sk =>
        dsimp only [PeScalar.roundOut]
        rw [hMul0 n1 e0 sk, hMul0 n2 e0 sk, f16Exact_round16_zero, f16Exact_round16_zero]
  cases inScale with
  | none => exact hTail neg1 neg2 e
  | some k =>
    have hEq : ∀ n, chainApply (some k) bias scale ⟨n, 0, e⟩ =
        chainApply none bias scale ⟨n != k.neg, 0, e + k.exp⟩ := fun n => by
      unfold chainApply; dsimp only; rw [hMul0 n e k]
    rw [hEq neg1, hEq neg2]; exact hTail _ _ _

theorem peF16Unary_neNorm (op : UnaryOp) {u : UInt16} (h : isF16NaN u = false) :
    peF16Unary op (neNorm u) = peF16Unary op u :=
  neNorm_congr_of_neg0 (peF16Unary op) h (by cases op <;> rfl)

theorem peF16Chain_neNorm (inScale bias scale : Option F16Exact) {u : UInt16}
    (h : isF16NaN u = false) :
    peF16Chain inScale bias scale (neNorm u) = peF16Chain inScale bias scale u :=
  neNorm_congr_of_neg0 (peF16Chain inScale bias scale) h
    (f16Exact_round16_chainApply_zero inScale bias scale false true (-24))

theorem neActOpDesc_eval_neNorm (op : NeActOpDesc) {u : UInt16} (h : isF16NaN u = false) :
    op.eval (neNorm u) = op.eval u := by
  cases op with
  | generalLut tbl preScale shift? =>
    exact lutTable_eval_neNorm tbl preScale shift? (neNorm_eq_of_not_nan h) false
  | _ => simp only [NeActOpDesc.eval, neRelu, neNorm_neNorm]

theorem evalDagUnaryOp_neNorm (op : DagNodeOp) {u : UInt16} (h : isF16NaN u = false) :
    evalDagUnaryOp op (neNorm u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs => exact peF16Unary_neNorm .abs h
  | peSquare => exact peF16Unary_neNorm .square h
  | peChain inScale bias scale => exact peF16Chain_neNorm _ _ _ h
  | neAct actOp => exact neActOpDesc_eval_neNorm actOp h

private theorem f16Exact_round16_roundOut_eq (a b : F16Exact)
    (h : F16Exact.round16 a = F16Exact.round16 b) :
    F16Exact.round16 (PeScalar.roundOut a) = F16Exact.round16 (PeScalar.roundOut b) := by
  dsimp only [PeScalar.roundOut]; rw [h]

theorem peF16Binary_neNorm_left (op : Machine.BinaryOp) {a : UInt16} (b : UInt16)
    (ha : isF16NaN a = false) :
    peF16Binary op (neNorm a) b = peF16Binary op a b := by
  refine neNorm_congr_of_neg0 (peF16Binary op · b) ha ?_
  unfold peF16Binary
  rw [show F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ from rfl,
      show F16Exact.ofBits 0x8000 = ⟨true, 0, -24⟩ from rfl]
  cases op with
  | add => dsimp only [BinaryOp.apply, PeScalar.add]; rw [f16Exact_add_zero_left false true (-24)]
  | sub => dsimp only [BinaryOp.apply, PeScalar.sub]; rw [f16Exact_add_zero_left false true (-24)]
  | mul => apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.mul]; simp [F16Exact.round16]
  | max =>
    apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.max]
    rw [f16Exact_le_zero_right (F16Exact.ofBits b) false true (-24)]
    split <;> first | rfl | rw [f16Exact_round16_zero, f16Exact_round16_zero]
  | min =>
    apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.min]
    rw [f16Exact_le_zero_left false true (-24) (F16Exact.ofBits b)]
    split <;> first | rfl | rw [f16Exact_round16_zero, f16Exact_round16_zero]

theorem peF16Binary_neNorm_right (op : Machine.BinaryOp) (a : UInt16) {b : UInt16}
    (hb : isF16NaN b = false) :
    peF16Binary op a (neNorm b) = peF16Binary op a b := by
  refine neNorm_congr_of_neg0 (peF16Binary op a ·) hb ?_
  unfold peF16Binary
  rw [show F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ from rfl,
      show F16Exact.ofBits 0x8000 = ⟨true, 0, -24⟩ from rfl]
  cases op with
  | add => dsimp only [BinaryOp.apply, PeScalar.add]; rw [f16Exact_add_zero_right _ false true (-24)]
  | sub =>
    dsimp only [BinaryOp.apply, PeScalar.sub]; simp only [Bool.not_false, Bool.not_true]
    rw [f16Exact_add_zero_right _ true false (-24)]
  | mul => apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.mul]; simp [F16Exact.round16]
  | max =>
    apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.max]
    rw [f16Exact_le_zero_left false true (-24) (F16Exact.ofBits a)]
    split <;> first | rfl | rw [f16Exact_round16_zero, f16Exact_round16_zero]
  | min =>
    apply f16Exact_round16_roundOut_eq; dsimp only [PeScalar.min]
    rw [f16Exact_le_zero_right (F16Exact.ofBits a) false true (-24)]
    split <;> first | rfl | rw [f16Exact_round16_zero, f16Exact_round16_zero]

theorem macProd_neNorm {x : UInt16} (w : UInt16) (hx : isF16NaN x = false) :
    macProd (neNorm x) w = macProd x w :=
  neNorm_congr_of_neg0 (macProd · w) hx rfl

theorem macProdQuant_neNorm {x : UInt16} (qz : Int) (hx : isF16NaN x = false) :
    macProdQuant (neNorm x) qz = macProdQuant x qz :=
  neNorm_congr_of_neg0 (macProdQuant · qz) hx rfl

private def NormRel16 (u1 u2 : UInt16) : Prop :=
  u2 = u1 ∨ (isF16NaN u1 = false ∧ u2 = neNorm u1)

private theorem NormRel16.congr {α : Type} (f : UInt16 → α) {u1 u2 : UInt16}
    (h : NormRel16 u1 u2) (hf : ∀ u, isF16NaN u = false → f (neNorm u) = f u) : f u2 = f u1 := by
  rcases h with rfl | ⟨hN, rfl⟩
  · rfl
  · exact hf u1 hN

private theorem list_foldl_congr_ws {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr_ws fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

private theorem array_foldl_congr_ws {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]; exact list_foldl_congr_ws h

private theorem evalNeConvPixel_neNorm
    {hin win cinW kh kw sy sx pt pl : Nat} {isDw edgePad : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hRel : ∀ c y x, NormRel16 (read1 c y x) (read2 c y x))
    (oc oy ox : Nat) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read2 weightAt biasAt oc oy ox edgePad =
      evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read1 weightAt biasAt oc oy ox edgePad := by
  unfold evalNeConvPixel; dsimp only; congr 1
  apply list_foldl_congr_ws; intro _ ci _
  apply array_foldl_congr_ws; intro _ tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only; congr 1
    cases edgePad <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split <;> first | rfl | exact (hRel _ _ _).congr (macProd · _) (fun _ h => macProd_neNorm _ h)

private theorem evalNeConvQuantIntPixel_neNorm
    {hin win cin kh kw pt pl : Nat} {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift : Nat} {relu : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scAt biasAt : Nat → UInt16}
    (hRel : ∀ c y x, NormRel16 (read1 c y x) (read2 c y x))
    (oc oy ox : Nat) :
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      read2 codeAt zpAt scAt biasAt oc oy ox =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      read1 codeAt zpAt scAt biasAt oc oy ox := by
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl (fun _ _ _ _ => Iff.rfl)
  intro ci _ _ _ _ _ _ _
  exact (hRel ci _ _).congr (macProdQuant · _) (fun _ h => macProdQuant_neNorm _ h)

private theorem readTensor_normRel {d : TensorDims} {t1 t2 : Tensor UInt16 d}
    (hEl : ∀ ch r col, NormRel16 (t1 ch r col) (t2 ch r col)) (c y x : Nat) :
    NormRel16
      (if hc : c < d.c ∧ y < d.h ∧ x < d.w then t1 ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (if hc : c < d.c ∧ y < d.h ∧ x < d.w then t2 ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) := by
  split
  · exact hEl _ _ _
  · exact Or.inl rfl

/-- Relation between full-width `vEnv1` (raw non-NaN inputs) and `vEnv2` (`neNorm`-ed inputs):
    graph inputs are `neNorm`-ed non-NaN copies, while all non-input (computed) values are
    bit-for-bit identical. -/
private def WEnvNormRel (env0 : List (ValueId × TensorDims)) (vEnv1 vEnv2 : DagEnv) : Prop :=
  ∀ v d t1, lookupDagVal vEnv1 v = some ⟨d, t1⟩ →
    ∃ t2, lookupDagVal vEnv2 v = some ⟨d, t2⟩ ∧
      (lookupShape env0 v = none → t2 = t1) ∧
      (∀ ch r col, NormRel16 (t1 ch r col) (t2 ch r col))

private theorem WEnvNormRel.cons_eq {env0 : List (ValueId × TensorDims)} {vEnv1 vEnv2 : DagEnv}
    (hRel : WEnvNormRel env0 vEnv1 vEnv2) (outId : ValueId) (outDims : TensorDims)
    (outT : Tensor UInt16 outDims) :
    WEnvNormRel env0 ((outId, ⟨outDims, outT⟩) :: vEnv1) ((outId, ⟨outDims, outT⟩) :: vEnv2) := by
  intro v d tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1
    exact ⟨_, rfl, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hRel v d tv1 hlv1

private theorem evalDagNode_wStrip_neNorm
    {env0 : List (ValueId × TensorDims)} {vEnv1 vEnv2 vEnv1' : DagEnv}
    {wFull : Nat} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hRel : WEnvNormRel env0 vEnv1 vEnv2)
    (hEv1 : evalDagNode vEnv1 nd = some vEnv1') :
    ∃ vEnv2', evalDagNode vEnv2 nd = some vEnv2' ∧ WEnvNormRel env0 vEnv1' vEnv2' := by
  cases nd with
  | unary inId outId dims op =>
    unfold evalDagNode at hEv1
    cases hlu1 : lookupDagVal vEnv1 inId with
    | none => simp [hlu1] at hEv1
    | some dv1 =>
      rcases dv1 with ⟨d1, t1⟩; simp only [hlu1] at hEv1
      split at hEv1
      · rename_i hdeq; subst hdeq; cases hEv1
        obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId d1 t1 hlu1
        have hOutEq : (fun ch r col => evalDagUnaryOp op (t2 ch r col)) =
            (fun ch r col => evalDagUnaryOp op (t1 ch r col)) :=
          funext fun ch => funext fun r => funext fun col =>
            (hEl ch r col).congr (evalDagUnaryOp op) (fun _ => evalDagUnaryOp_neNorm op)
        exact ⟨_, by simp [evalDagNode, hlu2, hOutEq], hRel.cons_eq outId d1 _⟩
      · cases hEv1
  | binary xId zId outId xDims zDims outDims binOp rev =>
    unfold evalDagNode at hEv1
    cases hluX1 : lookupDagVal vEnv1 xId with
    | none => simp [hluX1] at hEv1
    | some dvX =>
      cases hluZ1 : lookupDagVal vEnv1 zId with
      | none => simp [hluX1, hluZ1] at hEv1
      | some dvZ =>
        rcases dvX with ⟨dx, tx1⟩; rcases dvZ with ⟨dz, tz1⟩
        simp only [hluX1, hluZ1] at hEv1
        split at hEv1
        · rename_i hCond; rcases hCond with ⟨rfl, rfl, houtEq⟩
          split at hEv1
          · rename_i hb; cases hEv1
            obtain ⟨tx2, hluX2, _, hElX⟩ := hRel xId dx tx1 hluX1
            obtain ⟨tz2, hluZ2, _, hElZ⟩ := hRel zId dz tz1 hluZ1
            have hStep : ∀ (opM : Machine.BinaryOp) {u1 u2 v1 v2 : UInt16},
                NormRel16 u1 u2 → NormRel16 v1 v2 → peF16Binary opM u2 v2 = peF16Binary opM u1 v1 := by
              intro opM _ _ _ _ hu hv
              exact (hu.congr (peF16Binary opM · _) (fun _ h => peF16Binary_neNorm_left opM _ h)).trans
                (hv.congr (peF16Binary opM _ ·) (fun _ h => peF16Binary_neNorm_right opM _ h))
            have hOutEq :
                (fun ch r col =>
                  let a := tx2.bget hb.1 ch r col; let b := tz2.bget hb.2 ch r col
                  if rev then peF16Binary (peBinOpToMachine binOp) b a
                  else peF16Binary (peBinOpToMachine binOp) a b) =
                (fun ch r col =>
                  let a := tx1.bget hb.1 ch r col; let b := tz1.bget hb.2 ch r col
                  if rev then peF16Binary (peBinOpToMachine binOp) b a
                  else peF16Binary (peBinOpToMachine binOp) a b) := by
              funext ch r col; dsimp only [Tensor.bget]
              cases rev
              · exact hStep _ (hElX _ _ _) (hElZ _ _ _)
              · exact hStep _ (hElZ _ _ _) (hElX _ _ _)
            have hC : dx = dx ∧ dz = dz ∧ outDims = bcastDims dx dz := ⟨rfl, rfl, houtEq⟩
            refine ⟨_, ?_, hRel.cons_eq outId outDims _⟩
            dsimp only [evalDagNode]; rw [hluX2, hluZ2]; dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hb)]
            dsimp only at hOutEq ⊢; rw [hOutEq]
          · cases hEv1
        · cases hEv1
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    unfold evalDagNode at hEv1
    cases hlu1 : lookupDagVal vEnv1 inId with
    | none => simp [hlu1] at hEv1
    | some dv1 =>
      rcases dv1 with ⟨d1, t1⟩; simp only [hlu1] at hEv1
      cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
      | none => simp [hEff] at hEv1
      | some effBias? =>
        simp only [hEff] at hEv1
        split at hEv1
        · rename_i hdeq; subst hdeq; dsimp only at hEv1; cases hEv1
          obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId d1 t1 hlu1
          refine ⟨_, ?_, hRel.cons_eq outId outDims _⟩
          dsimp only [evalDagNode]; rw [hlu2, hEff]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true rfl)]
          refine congrArg (fun f => some ((outId, ⟨outDims, f⟩) :: vEnv2)) ?_
          funext ch r col
          exact congrArg act.eval (evalNeConvPixel_neNorm (readTensor_normRel hEl) ch.val (r.val / vy) (col.val / hx))
        · cases hEv1
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    unfold evalDagNode at hEv1
    cases hlu1 : lookupDagVal vEnv1 inId with
    | none => simp [hlu1] at hEv1
    | some dv1 =>
      rcases dv1 with ⟨d1, t1⟩; simp only [hlu1] at hEv1
      split at hEv1
      · rename_i hdeq; subst hdeq; dsimp only at hEv1
        cases hEq1 : evalNeConvQuantTensor d1 outDims kh kw pt pl qWeights bias? act t1 with
        | none => simp [hEq1] at hEv1
        | some outT1 =>
          simp only [hEq1, Option.some.injEq] at hEv1; subst hEv1
          obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId d1 t1 hlu1
          have hReadRel := readTensor_normRel hEl
          have hEq2 : evalNeConvQuantTensor d1 outDims kh kw pt pl qWeights bias? act t2 = some outT1 := by
            unfold evalNeConvQuantTensor at hEq1 ⊢
            cases hQW : qWeights with
            | pal wWidth pal codes =>
              simp only [hQW, Option.some.injEq] at hEq1 ⊢; rw [← hEq1]
              funext oc oy ox; exact congrArg act.eval (evalNeConvPixel_neNorm hReadRel oc.val oy.val ox.val)
            | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
              simp only [hQW] at hEq1 ⊢
              cases hbi : bias? with
              | none =>
                simp only [hbi, Option.some.injEq] at hEq1 ⊢; rw [← hEq1]
                funext oc oy ox; exact congrArg act.eval (evalNeConvQuantIntPixel_neNorm hReadRel oc.val oy.val ox.val)
              | some b =>
                simp only [hbi] at hEq1 ⊢
                cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? with
                | error _ => simp [hf] at hEq1
                | ok p =>
                  simp only [hf, Option.some.injEq] at hEq1 ⊢; rw [← hEq1]
                  funext oc oy ox; exact congrArg act.eval (evalNeConvQuantIntPixel_neNorm hReadRel oc.val oy.val ox.val)
          exact ⟨_, by simp only [evalDagNode, hlu2, hEq2, ↓reduceDIte], hRel.cons_eq outId outDims outT1⟩
      · cases hEv1
  | _ => cases hElig

private theorem evalDagNodes_wStrip_neNorm {env0 : List (ValueId × TensorDims)} {wFull : Nat} :
    ∀ {vEnv1 vEnv2 vEnv1F : DagEnv} {nodes : List DagAneNode},
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      WEnvNormRel env0 vEnv1 vEnv2 →
      evalDagNodes vEnv1 nodes = some vEnv1F →
      ∃ vEnv2F, evalDagNodes vEnv2 nodes = some vEnv2F ∧ WEnvNormRel env0 vEnv1F vEnv2F
  | _, vEnv2, _, [], _, hRel, hEv1 => by cases hEv1; exact ⟨vEnv2, rfl, hRel⟩
  | vEnv1, vEnv2, _, nd :: rest, hEligAll, hRel, hEv1 => by
    unfold evalDagNodes at hEv1
    cases h1 : evalDagNode vEnv1 nd with
    | none => simp [h1] at hEv1
    | some vEnv1' =>
      simp only [h1] at hEv1
      obtain ⟨vEnv2', h2, hRel'⟩ := evalDagNode_wStrip_neNorm (hEligAll nd (List.mem_cons_self ..)) hRel h1
      obtain ⟨vEnv2F, hRest2, hRelF⟩ :=
        evalDagNodes_wStrip_neNorm (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx)) hRel' hEv1
      exact ⟨vEnv2F, by simp [evalDagNodes, h2, hRest2], hRelF⟩

-- ============================================================================
-- 4. Pointwise W-Strip Evaluation Equivalence (`stripNodeW`)
-- ============================================================================

/-- Slice columns `[w0, w1)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensorW (fullD : TensorDims) (t : Tensor UInt16 fullD) (w0 w1 : Nat)
    (hW1 : w1 ≤ fullD.w) : Tensor UInt16 { fullD with w := w1 - w0 } :=
  fun ch r dx => t ch r ⟨w0 + dx.val, by have := dx.isLt; dsimp only at this; omega⟩

private def stripShapeEnvW (curW : Nat) (sEnv : List (ValueId × TensorDims)) :
    List (ValueId × TensorDims) :=
  sEnv.map fun p => (p.1, { p.2 with w := curW })

private theorem lookupShape_stripShapeEnvW (curW : Nat) (sEnv : List (ValueId × TensorDims))
    (v : ValueId) :
    lookupShape (stripShapeEnvW curW sEnv) v =
      (lookupShape sEnv v).map fun d => { d with w := curW } := by
  induction sEnv with
  | nil => rfl
  | cons p rest ih =>
    unfold stripShapeEnvW; simp only [List.map_cons, lookupShape]
    by_cases hEq : p.1 == v
    · simp [hEq]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem dagNodeValid_stripNodeW {sEnv : List (ValueId × TensorDims)}
    {wFull curW : Nat} {nd : DagAneNode}
    (hCurW : 0 < curW)
    (hNdV : nd.Valid sEnv)
    (hElig : checkWStripNodeEligible wFull nd = .ok ()) :
    (stripNodeW curW nd).Valid (stripShapeEnvW curW sEnv) := by
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hOpV⟩
    exact ⟨hc0, hh0, hCurW, by simp [lookupShape_stripShapeEnvW, hFresh],
      by simp [lookupShape_stripShapeEnvW, hIn], hOpV⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hX, hZ, _, _, _⟩
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    have hxEq : xDims = outDims := tensorDims_eq_of_beq hE.1.2
    have hzEq : zDims = outDims := tensorDims_eq_of_beq hE.2
    subst xDims; subst zDims
    exact ⟨hc0, hh0, hCurW, by simp [lookupShape_stripShapeEnvW, hFresh],
      by simp [lookupShape_stripShapeEnvW, hX], by simp [lookupShape_stripShapeEnvW, hZ],
      by simp [bcastDims],
      ⟨hc0, hh0, hCurW, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
      ⟨hc0, hh0, hCurW, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩⟩
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hhx, hvy, _, _, hpt, hpl, _, _, _, hwSz, hbSz, hActV, hEff⟩
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hc0, hh0, hCurW, by simp [lookupShape_stripShapeEnvW, hFresh],
      by simp [lookupShape_stripShapeEnvW, hIn], hic0, hih0, hCurW, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hhx, hvy, Nat.mod_one _, Nat.mod_one _, hpt, hpl,
      (fun hc => by cases hc), (fun _ => by omega), (fun _ => by omega),
      hwSz, hbSz, hActV, hEff⟩
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hK, hPt, hPl, hQW, hBiasOk, hActV, hActQ⟩
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hc0, hh0, hCurW, by simp [lookupShape_stripShapeEnvW, hFresh],
      by simp [lookupShape_stripShapeEnvW, hIn], hic0, hih0, hCurW, hK, hPt, hPl, hQW, hBiasOk, hActV, hActQ⟩
  | _ => cases hElig

private theorem dagNodesValid_stripNodeW {wFull curW : Nat} (hCurW : 0 < curW) :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      DagNodesValid (stripShapeEnvW curW sEnv) (nodes.map (stripNodeW curW)) (stripShapeEnvW curW sEnvOut)
  | _, _, [], hV, _ => by subst hV; rfl
  | _, _, nd :: rest, ⟨hNdV, hRestV⟩, hEligAll => by
    have hEligNd := hEligAll nd (List.mem_cons_self ..)
    have hOutId : (stripNodeW curW nd).outId = nd.outId := by cases nd <;> rfl
    have hOutDims : (stripNodeW curW nd).outDims = { nd.outDims with w := curW } := by
      cases nd <;> first | rfl | cases hEligNd
    refine ⟨dagNodeValid_stripNodeW hCurW hNdV hEligNd, ?_⟩
    rw [hOutId, hOutDims]
    exact dagNodesValid_stripNodeW hCurW hRestV (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx))

/-- Invariant relating full-width `vEnvFull` and W-sliced `vEnvStrip` on column band `[w0, w1)`. -/
private def WEnvSliceMatch (wFull w0 w1 : Nat) (hW1 : w1 ≤ wFull) (vEnvFull vEnvStrip : DagEnv) : Prop :=
  ∀ v d tFull, lookupDagVal vEnvFull v = some ⟨d, tFull⟩ →
    ∃ (_ : d.h = 1) (hW : d.w = wFull),
      lookupDagVal vEnvStrip v = some ⟨{ d with w := w1 - w0 }, sliceTensorW d tFull w0 w1 (hW.symm ▸ hW1)⟩

private theorem WEnvSliceMatch.cons {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (outId : ValueId) {outDims : TensorDims} (hOutH : outDims.h = 1) (hOutW : outDims.w = wFull)
    (outT : Tensor UInt16 outDims) :
    WEnvSliceMatch wFull w0 w1 hW1
      ((outId, ⟨outDims, outT⟩) :: vEnvFull)
      ((outId, ⟨{ outDims with w := w1 - w0 }, sliceTensorW outDims outT w0 w1 (hOutW.symm ▸ hW1)⟩) :: vEnvStrip) := by
  intro v dv1 tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1; exact ⟨hOutH, hOutW, rfl⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hMatch v dv1 tv1 hlv1

private theorem bcastIdx_of_lt {n i : Nat} (h : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  by_cases h1 : (n == 1) = true
  · have : n = 1 := beq_iff_eq.mp h1; simp [h1]; omega
  · simp [h1]

private theorem stripW_neConv1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    let tSlice := sliceTensorW inDims t w0 w1 hW1
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < w1 - w0 then tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    evalNeConvPixel inDims.h (w1 - w0) inDims.c 1 1 1 1 0 0 false readLocal weightAt biasAt oc oy dx =
      evalNeConvPixel inDims.h inDims.w inDims.c 1 1 1 1 0 0 false readGlobal weightAt biasAt oc oy (w0 + dx) := by
  intro tSlice readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; congr 1
  apply list_foldl_congr_ws; intro _ ci _
  apply array_foldl_congr_ws; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, _⟩ := convPhaseTapSlots_mem_lt htpMem
    have htp0 : tp = 0 := by omega
    subst htp0
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.zero_mod,
      Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast, Int.natCast_nonneg, true_and,
      Int.ofNat_lt, hdx, show w0 + dx < inDims.w by omega, and_true]
    by_cases hy : oy < inDims.h
    · simp only [hy, ↓reduceIte, readLocal, readGlobal, tSlice, sliceTensorW]
      by_cases hch : ci < inDims.c
      · simp [hch, hdx, show w0 + dx < inDims.w by omega]
      · simp [hch]
    · simp only [hy, ↓reduceIte]

private theorem stripW_neConvQuantInt1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims)
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scAt biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    let tSlice := sliceTensorW inDims t w0 w1 hW1
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < w1 - w0 then tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    evalNeConvQuantIntPixel inDims.h (w1 - w0) inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu readLocal codeAt zpAt scAt biasAt oc oy dx =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu readGlobal codeAt zpAt scAt biasAt oc oy (w0 + dx) := by
  intro tSlice readLocal readGlobal
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky kx hkx
    have hky0 : ky = 0 := by omega
    have hkx0 : kx = 0 := by omega
    subst hky0 hkx0
    constructor <;> omega
  · intro ci hci ky hky kx hkx h1 _
    have hky0 : ky = 0 := by omega
    have hkx0 : kx = 0 := by omega
    subst hky0 hkx0
    have hyLt : oy < inDims.h := by omega
    have hwdxLt : w0 + dx < inDims.w := by omega
    have hReadEq : readLocal ci (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat (((dx + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat =
        readGlobal ci (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat ((((w0 + dx) + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat := by
      simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast,
        readLocal, readGlobal, tSlice, sliceTensorW, hci, hyLt, hdx, hwdxLt, and_self, ↓reduceDIte]
    rw [hReadEq]

private theorem evalDagNode_stripNodeW_neConv
    {wFull w0 w1 : Nat} (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {hx vy : Nat} {edgePad : Bool}
    (hElig : checkWStripNodeEligible wFull
      (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull
      (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) = some vEnvFull') :
    ∃ vEnvStrip',
      evalDagNode vEnvStrip (stripNodeW (w1 - w0)
        (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad)) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hE
  rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  unfold evalDagNode at hEvFull
  cases hlu : lookupDagVal vEnvFull inId with
  | none => simp [hlu] at hEvFull
  | some dv =>
    rcases dv with ⟨d, t⟩; simp only [hlu, Nat.mul_one] at hEvFull
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEvFull
    | some effBias? =>
      simp only [hEff] at hEvFull
      split at hEvFull
      · rename_i hdeq; subst hdeq; dsimp only at hEvFull; cases hEvFull
        obtain ⟨_, _, hluS⟩ := hMatch inId d t hlu
        refine ⟨_, ?_, hMatch.cons outId hOutH hOutW _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [hluS]; simp only [Nat.mul_one, hEff, ↓reduceDIte]
        refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
        funext ch r dx
        dsimp only [sliceTensorW]
        simp only [Nat.div_one, Nat.mod_one, Nat.add_zero]
        exact congrArg act.eval (stripW_neConv1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
      · cases hEvFull

private theorem evalDagNode_stripNodeW_neConvQuant
    {wFull w0 w1 : Nat} (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw pt pl : Nat} {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    (hElig : checkWStripNodeEligible wFull
      (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull
      (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) = some vEnvFull') :
    ∃ vEnvStrip',
      evalDagNode vEnvStrip (stripNodeW (w1 - w0)
        (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act)) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
  rcases hE with ⟨⟨⟨⟨⟨⟨⟨_, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  unfold evalDagNode at hEvFull
  cases hlu : lookupDagVal vEnvFull inId with
  | none => simp [hlu] at hEvFull
  | some dv =>
    rcases dv with ⟨d, t⟩; simp only [hlu] at hEvFull
    split at hEvFull
    · rename_i hdeq; subst hdeq; dsimp only at hEvFull
      cases hEqFull : evalNeConvQuantTensor d outDims 1 1 0 0 qWeights bias? act t with
      | none => simp [hEqFull] at hEvFull
      | some outTFull =>
        simp only [hEqFull, Option.some.injEq] at hEvFull; subst hEvFull
        obtain ⟨_, _, hluS⟩ := hMatch inId d t hlu
        have hEqStrip : evalNeConvQuantTensor { d with w := w1 - w0 } { outDims with w := w1 - w0 }
            1 1 0 0 qWeights bias? act (sliceTensorW d t w0 w1 (hInW.symm ▸ hW1)) =
            some (sliceTensorW outDims outTFull w0 w1 (hOutW.symm ▸ hW1)) := by
          unfold evalNeConvQuantTensor at hEqFull ⊢
          cases hQW : qWeights with
          | pal wWidth pal codes =>
            simp only [hQW, Option.some.injEq] at hEqFull ⊢; rw [← hEqFull]
            funext ch r dx; dsimp only [sliceTensorW]
            exact congrArg act.eval (stripW_neConv1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
          | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
            simp only [hQW] at hEqFull ⊢
            cases hbi : bias? with
            | none =>
              simp only [hbi, Option.some.injEq] at hEqFull ⊢; rw [← hEqFull]
              funext ch r dx; dsimp only [sliceTensorW]
              exact congrArg act.eval (stripW_neConvQuantInt1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
            | some b =>
              simp only [hbi] at hEqFull ⊢
              cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? with
              | error _ => simp [hf] at hEqFull
              | ok p =>
                simp only [hf, Option.some.injEq] at hEqFull ⊢; rw [← hEqFull]
                funext ch r dx; dsimp only [sliceTensorW]
                exact congrArg act.eval (stripW_neConvQuantInt1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
        exact ⟨_, by simp only [stripNodeW, evalDagNode, hluS, hEqStrip, ↓reduceDIte],
          hMatch.cons outId hOutH hOutW outTFull⟩
    · cases hEvFull

private theorem evalDagNode_stripNodeW
    {wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull nd = some vEnvFull') :
    ∃ vEnvStrip', evalDagNode vEnvStrip (stripNodeW (w1 - w0) nd) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  cases nd with
  | unary inId outId dims op =>
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    rcases hE with ⟨hH1, hWF⟩
    unfold evalDagNode at hEvFull
    cases hlu : lookupDagVal vEnvFull inId with
    | none => simp [hlu] at hEvFull
    | some dv =>
      rcases dv with ⟨d, t⟩; simp only [hlu] at hEvFull
      split at hEvFull
      · rename_i hdeq; subst hdeq; cases hEvFull
        obtain ⟨_, _, hluS⟩ := hMatch inId d t hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [hluS]; simp only [↓reduceDIte]; rfl,
          hMatch.cons outId hH1 hWF _⟩
      · cases hEvFull
  | binary xId zId outId xDims zDims outDims binOp rev =>
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    have hOutH : outDims.h = 1 := hE.1.1.1.2
    have hOutW : outDims.w = wFull := hE.1.1.2
    have hxEq : xDims = outDims := tensorDims_eq_of_beq hE.1.2
    have hzEq : zDims = outDims := tensorDims_eq_of_beq hE.2
    subst xDims; subst zDims
    unfold evalDagNode at hEvFull
    cases hluX : lookupDagVal vEnvFull xId with
    | none => simp [hluX] at hEvFull
    | some dvX =>
      cases hluZ : lookupDagVal vEnvFull zId with
      | none => simp [hluX, hluZ] at hEvFull
      | some dvZ =>
        rcases dvX with ⟨dx, tx⟩; rcases dvZ with ⟨dz, tz⟩
        simp only [hluX, hluZ] at hEvFull
        split at hEvFull
        · rename_i hCond; rcases hCond with ⟨hdx, hdz, _⟩; subst dx; subst dz
          split at hEvFull
          · rename_i hb; cases hEvFull
            obtain ⟨_, _, hluXS⟩ := hMatch xId outDims tx hluX
            obtain ⟨_, _, hluZS⟩ := hMatch zId outDims tz hluZ
            have hbxS : BcastValid { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } :=
              ⟨hb.1.1, hb.1.2.1, by dsimp only; omega, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
            have hbgetEq : ∀ (t : Tensor UInt16 outDims) (ch : Fin outDims.c) (r : Fin outDims.h) (dx : Fin (w1 - w0)),
                (sliceTensorW outDims t w0 w1 (hOutW.symm ▸ hW1)).bget hbxS ch r dx =
                  t.bget hb.1 ch r ⟨w0 + dx.val, by have := dx.isLt; omega⟩ := by
              intro t ch r dx; unfold Tensor.bget sliceTensorW
              congr 1; apply Fin.ext; dsimp only
              rw [bcastIdx_of_lt (show w0 + dx.val < outDims.w by have := dx.isLt; omega),
                  bcastIdx_of_lt dx.isLt]
            have hC : { outDims with w := w1 - w0 } = { outDims with w := w1 - w0 } ∧
                { outDims with w := w1 - w0 } = { outDims with w := w1 - w0 } ∧
                { outDims with w := w1 - w0 } = bcastDims { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } :=
              ⟨rfl, rfl, by simp [bcastDims]⟩
            refine ⟨_, ?_, hMatch.cons outId hOutH hOutW _⟩
            dsimp only [stripNodeW, evalDagNode]; rw [hluXS, hluZS]; dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true ⟨hbxS, hbxS⟩)]
            refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
            funext ch r dx; dsimp only [sliceTensorW]
            rw [hbgetEq tx ch r dx, hbgetEq tz ch r dx]
          · cases hEvFull
        · cases hEvFull
  | neConv => exact evalDagNode_stripNodeW_neConv hW1 hElig hMatch hEvFull
  | neConvQuant => exact evalDagNode_stripNodeW_neConvQuant hW1 hElig hMatch hEvFull
  | _ => cases hElig

private theorem evalDagNodes_stripNodeW
    {wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull) :
    ∀ {vEnvFull vEnvStrip vEnvFullF : DagEnv} {nodes : List DagAneNode},
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip →
      evalDagNodes vEnvFull nodes = some vEnvFullF →
      ∃ vEnvStripF, evalDagNodes vEnvStrip (nodes.map (stripNodeW (w1 - w0))) = some vEnvStripF ∧
        WEnvSliceMatch wFull w0 w1 hW1 vEnvFullF vEnvStripF
  | _, vEnvStrip, _, [], _, hMatch, hEv => by cases hEv; exact ⟨vEnvStrip, rfl, hMatch⟩
  | vEnvFull, vEnvStrip, _, nd :: rest, hEligAll, hMatch, hEv => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode vEnvFull nd with
    | none => simp [h1] at hEv
    | some vEnvFull' =>
      simp only [h1] at hEv
      obtain ⟨vEnvStrip', h1S, hMatch'⟩ :=
        evalDagNode_stripNodeW hW01 hW1 (hEligAll nd (List.mem_cons_self ..)) hMatch h1
      obtain ⟨vEnvStripF, hRestS, hMatchF⟩ :=
        evalDagNodes_stripNodeW hW01 hW1 (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx)) hMatch' hEv
      exact ⟨vEnvStripF, by simp [evalDagNodes, h1S, hRestS], hMatchF⟩

-- ============================================================================
-- 5. `outputWStripSurfRegionAt` Column-Band & Packed-Slot Preservation
-- ============================================================================

private theorem alignUp64_wStrip_le {d : TensorDims} {w0 w1 : Nat}
    (hw032 : w0 % 32 = 0) (hw01 : w0 ≤ w1) (hw1 : w1 ≤ d.w) :
    2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
  rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) (by omega),
      show 2 * w0 + 2 * (w1 - w0) = 2 * w1 by omega]
  exact alignUp64_mono (by omega)

private theorem outputWStrip_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 : Nat}
    (hH1 : d.h = 1) (hcPos : 0 < d.c)
    (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true) :
    dst.port.base = slotOff + 2 * w0 ∧
    dst.port.layout = .chw ∧
    (d.c > 1 → dst.port.chanStride = surfRow d) ∧
    dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ slotOff + surfSpan d := by
  have ⟨_, hLay, hBase, _, hChan⟩ := memRegionEquiv_elim hEquiv
  dsimp only [outputWStripSurfRegionAt] at hLay hBase hChan
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hSpanEq : surfSpan d = d.c * surfRow d := by unfold surfSpan; rw [hPlaneEq]
  have hSumAlign := alignUp64_wStrip_le hw032 (by omega) hw1
  have hChanGt1 : d.c > 1 → dst.port.chanStride = surfRow d := fun hc1 => by
    rcases hChan with hcEq1 | hChEq
    · omega
    · rw [hChEq, hPlaneEq]
  refine ⟨hBase, hLay, hChanGt1, ?_⟩
  unfold MemPort.extent; rw [hLay, hBase]; dsimp only
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  by_cases hc1 : d.c = 1
  · rw [hSpanEq, hc1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]; omega
  · rw [hChanGt1 (by omega), hSpanEq]
    have hMulDvd : ((d.c - 1) * surfRow d) % 64 = 0 := by rw [Nat.mul_mod, surfRow, alignUp64_dvd]; simp
    rw [Nat.add_comm (2 * (w1 - w0)), alignUp64_add_mul64 _ _ hMulDvd, ← mul_sub_one_add hcPos]
    omega

private theorem memPort_coordOf_disjoint_ws {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold MemPort.extent memPortStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · have hgeExt := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
      split
      · rename_i hcond; rcases hcond with ⟨hch, hy, _, hx⟩
        have h1 := Nat.div_add_mod (b - p.base) p.chanStride; rw [Nat.mul_comm p.chanStride] at h1
        have h2 := Nat.div_add_mod ((b - p.base) % p.chanStride) p.rowStride; rw [Nat.mul_comm p.rowStride] at h2
        have h3 := Nat.mul_le_mul_right p.chanStride (show (b - p.base) / p.chanStride ≤ c - 1 by omega)
        have h4 := Nat.mul_le_mul_right p.rowStride (show (b - p.base) % p.chanStride / p.rowStride ≤ h - 1 by omega)
        omega
      · rfl
    · rcases hs with ⟨_, _, _, _, hrow⟩
      have hgeExt := alignUp64_ge (h * p.rowStride)
      have hrowPos : 0 < p.rowStride := Nat.lt_of_lt_of_le (Nat.mul_pos hc0 (by omega)) hrow
      split
      · rename_i hcond; rcases hcond with ⟨_, hy, _, _⟩
        have h1 := Nat.div_add_mod (b - p.base) p.rowStride; rw [Nat.mul_comm p.rowStride] at h1
        have hmod := Nat.mod_lt (b - p.base) hrowPos
        have h2 : ((b - p.base) / p.rowStride + 1) * p.rowStride ≤ h * p.rowStride := Nat.mul_le_mul_right _ hy
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      · rfl

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` through any `dst` equivalent to
    `outputWStripSurfRegionAt out0 d slotOff w0` leaves every byte outside
    `[slotOff, slotOff + surfSpan d)` completely untouched. -/
theorem outputWStrip_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 b : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hOutSlot : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  have ⟨hBase, _, _, hEndLe⟩ := outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv
  have hDisj : b < dst.port.base ∨ dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by omega
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := by simpa [hH1] using hDstV.2.2.2
  exact ⟨memPort_coordOf_disjoint_ws hs hDstV.1 (by omega) (by omega) hDisj,
    memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b hDisj⟩

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` preserves every column `col < w0`
    and (when `w1 < d.w → (w1 - w0) % 32 = 0`) every column `col ≥ w1` across all channels. -/
theorem outputWStrip_outside_col
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 ch col : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hTail32 : w1 < d.w → (w1 - w0) % 32 = 0)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hch : ch < d.c) (hcol : col < d.w) (hOther : col < w0 ∨ w1 ≤ col) :
    let b := slotOff + surfOffset d ch 0 col
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  intro b
  have ⟨hBase, hLay, hChanGt1, _⟩ := outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := by simpa [hH1] using hDstV.2.2.2
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hbEq : b = slotOff + ch * surfRow d + 2 * col := by
    simp only [b, surfOffset, hPlaneEq, Nat.zero_mul, Nat.add_zero]; omega
  have hSumAlign := alignUp64_wStrip_le hw032 (by omega) hw1
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; simp [hltBase], by unfold MemPort.inWrittenRow; rw [hLay]; simp [hltBase]⟩
  · have hAlignGe := alignUp64_ge (2 * (w1 - w0))
    by_cases hc1 : d.c = 1
    · obtain rfl : ch = 0 := by omega
      rcases hOther with hLt | hGe
      · exfalso; omega
      · have hAlignEq : alignUp (2 * (w1 - w0)) 64 = 2 * (w1 - w0) :=
          alignUp64_of_dvd _ (by have := hTail32 (by omega); omega)
        have hExtEq : dst.port.extent d.c 1 (w1 - w0) = 2 * (w1 - w0) := by
          unfold MemPort.extent; rw [hLay, hc1]; simp [hAlignEq]
        have hDisj : dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by omega
        exact ⟨memPort_coordOf_disjoint_ws hs hDstV.1 (by omega) (by omega) (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b (Or.inr hDisj)⟩
    · have hChEq : dst.port.chanStride = surfRow d := hChanGt1 (by omega)
      have hRemGe : alignUp (2 * (w1 - w0)) 64 ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChEq, hBase, hbEq]
        rcases hOther with hLt | hGe
        · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by subst hc0; simp at hbEq; omega
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) =
              (ch - 1) * surfRow d + (surfRow d - 2 * w0 + 2 * col) := by
            rw [← mul_sub_one_add hchPos]; omega
          rw [hDiff, (div_mod_linear (a := ch - 1) (show surfRow d - 2 * w0 + 2 * col < surfRow d by omega)).2]
          omega
        · have hAlignEq := alignUp64_of_dvd (2 * (w1 - w0)) (by have := hTail32 (by omega); omega)
          have hRowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) =
              ch * surfRow d + (2 * col - 2 * w0) := by omega
          rw [hDiff, (div_mod_linear (a := ch) (show 2 * col - 2 * w0 < surfRow d by omega)).2, hAlignEq]
          omega
      let rem := (b - dst.port.base) % dst.port.chanStride
      have hNotBoth : ¬(rem / dst.port.rowStride < 1 ∧ rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64) := by
        intro ⟨hy, hxb⟩
        have hdm := Nat.div_add_mod rem dst.port.rowStride
        rw [Nat.lt_one_iff.mp hy, Nat.mul_zero, Nat.zero_add] at hdm; omega
      constructor
      · unfold MemPort.coordOf; simp only [hltBase, ↓reduceIte, hLay]
        have hFalse : ¬((b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < 1 ∧ rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < w1 - w0) := fun ⟨_, hy, _, hx⟩ => hNotBoth ⟨hy, by omega⟩
        change (if (b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < 1 ∧ rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < w1 - w0 then some _ else none) = none
        simp only [hFalse, ↓reduceIte]
      · unfold MemPort.inWrittenRow; rw [hLay]; dsimp only
        split
        · rfl
        · change (decide ((b - dst.port.base) / dst.port.chanStride < d.c) &&
            decide (rem / dst.port.rowStride < 1) &&
            decide (rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64)) = false
          by_cases hy : rem / dst.port.rowStride < 1
          · simp [show ¬(rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64) from fun h => hNotBoth ⟨hy, h⟩]
          · simp [hy]

-- ============================================================================
-- 6. Raw `validateDagViewCopy` Soundness (Producing `neNorm`-ed Output)
-- ============================================================================

private theorem validateDagViewCopy_sound_neNorm
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨hNodupB, hVal⟩ := ex_bind_guard_ws hVal
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, taskKind_eq_of_beq hView, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal
    obtain ⟨hClsRaw, hVal⟩ := ex_bind_guard_ws hVal
    have hCls := taskKind_eq_of_beq hClsRaw
    obtain ⟨_, hDwReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hDwDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨hPgi, hVal⟩ := ex_bind_guard_ws hVal; have hPgi := beq_iff_eq.mp hPgi
    obtain ⟨_, hNcReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hKindDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hWideDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨hNcOk, hVal⟩ := ex_bind_guard_ws hVal; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨_, hNtReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hOcgDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨hOcg, hVal⟩ := ex_bind_guard_ws hVal; have hOcg := beq_iff_eq.mp hOcg
    obtain ⟨_, hOpReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hNoShDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hReluDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hLutDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨hBits, hVal⟩ := ex_bind_guard_ws hVal; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hRelu0⟩
    obtain ⟨_, hScReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hScDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨hSc, hOne⟩ := ex_bind_guard_ws hVal; have hSc := beq_iff_eq.mp hSc
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
      hLutDec, hLut0, hRelu0, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

-- ============================================================================
-- 7. `validateWSliceTasks_sound`, `validateWStitchTasks_sound`, & Loop Induction
-- ============================================================================

private theorem surfaceOf_getD_wStripInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (hH1 : fullD.h = 1) (t : Tensor UInt16 fullD) {w0 w1 : Nat} (hW1 : w1 ≤ fullD.w)
    (ch : Fin fullD.c) (r : Fin fullD.h) (dx : Fin (w1 - w0)) :
    (surfaceOf fullD t).getD
      ((inputWStripSurfRegion s fullD w0).port.offset ch.val r.val dx.val / 2) none =
    some (sliceTensorW fullD t w0 w1 hW1 ch r dx) := by
  have hr0 : r.val = 0 := by omega
  have hOffEq : (inputWStripSurfRegion s fullD w0).port.offset ch.val r.val dx.val =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val r.val (w0 + dx.val) := by
    simp only [inputWStripSurfRegion, MemPort.offset, hr0, Nat.zero_add, Nat.zero_mul]; omega
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch r ⟨w0 + dx.val, by omega⟩

private def WInputsMatch (wFull : Nat) (vEnvFull : DagEnv)
    (inPairs : List (ValidatedSurface × DagAneInput)) (st : ProgState) : Prop :=
  ∀ surf inp, (surf, inp) ∈ inPairs →
    0 < inp.dims.c ∧ inp.dims.h = 1 ∧ inp.dims.w = wFull ∧
    ∃ t : Tensor UInt16 inp.dims,
      lookupDagVal vEnvFull inp.id = some ⟨inp.dims, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf inp.dims t)

private theorem validateWSliceTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip : DagEnv}
    (hSliceNorm : ∀ v d t, lookupDagVal vEnvFull v = some ⟨d, t⟩ →
      (hdw : d.w = wFull) →
      lookupDagVal vEnvStrip v =
        some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hW1) ch r dx)⟩) :
    ∀ {inPairs : List (ValidatedSurface × DagAneInput)} {taskId : Nat}
      {tasks remTasks : List DecodedTask} {nextTaskId : Nat}
      {loc locFinal : LiveLocMap} {st : ProgState},
      WInputsMatch wFull vEnvFull inPairs st →
      LiveStateMatch out0 vEnvStrip loc st →
      validateWSliceTasks info out0 w0 (w1 - w0) inPairs taskId tasks loc =
        .ok (locFinal, nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        stFinal.outputs = st.outputs ∧
        LiveStateMatch out0 vEnvStrip locFinal stFinal
  | [], _, _, _, _, _, _, st, _, hInv, hVal => by
    cases hVal; exact ⟨st, [], rfl, rfl, rfl, rfl, rfl, hInv⟩
  | (surf, inp) :: restIns, taskId, task :: restTasks, remTasks, nextTaskId, loc, locFinal, st,
      hInM, hInv, hVal => by
    unfold validateWSliceTasks at hVal
    obtain ⟨⟨dst, stages⟩, hCopy, hVal1⟩ := ex_bind_ws hVal; dsimp only at hVal1
    obtain ⟨hNotOutB, hVal2⟩ := ex_bind_guard_ws hVal1
    have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
    obtain ⟨_, hDisjAll, hVal3⟩ := ex_bind_ws hVal2
    obtain ⟨_, hStageAll, hRestVal⟩ := ex_bind_ws hVal3
    obtain ⟨hcPos, hH1, hWF, t, htLookup, hRead⟩ := hInM surf inp (List.mem_cons_self ..)
    have hSrcM : RegionMatches st (inputWStripSurfRegion surf inp.dims w0)
        { inp.dims with w := w1 - w0 } (sliceTensorW inp.dims t w0 w1 (hWF.symm ▸ hW1)) :=
      ⟨surfaceOf inp.dims t, hRead, fun ch r dx =>
        surfaceOf_getD_wStripInputPort surf inp.dims hH1 t (hWF.symm ▸ hW1) ch r dx⟩
    have hPosStrip : 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < w1 - w0 := ⟨hcPos, by omega, by omega⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound_neNorm (hwx := hwx) (totalTasks := totalTasks)
        hPosStrip hInv.1 hSrcM hCopy
    have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 hNotOut
    have hInM1 : WInputsMatch wFull vEnvFull restIns st1 := fun s' inp' hm => by
      obtain ⟨hc', hh', hw', t', hl', hr'⟩ := hInM s' inp' (List.mem_cons_of_mem _ hm)
      exact ⟨hc', hh', hw', t', hl', by simpa [ProgState.readBuf, hOutPres1.1] using hr'⟩
    have hInv1 : LiveStateMatch out0 vEnvStrip
        ((inp.id, dst, { inp.dims with w := w1 - w0 }, true) :: loc) st1 := by
      refine ⟨hOuts1, fun v reg d normed hm => ?_⟩
      rcases List.mem_cons.mp hm with hEq | hm'
      · cases hEq
        exact ⟨hDstV, _, hSliceNorm inp.id inp.dims t htLookup hWF, hDstM1, fun _ _ _ _ => neNorm_neNorm _⟩
      · obtain ⟨hRegV, tv, htvLu, hRegM, hRegN⟩ := hInv.2 v reg d normed hm'
        exact ⟨hRegV, tv, htvLu,
          hFrame1 reg d tv hRegV hRegM (checkDisjointAll_elim hDisjAll v reg d normed hm')
            (checkStageDisjointAll_elim hStageAll v reg d normed hm'), hRegN⟩
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutRest, hInvF⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hW01 hW1 hSliceNorm hInM1 hInv1 hRestVal
    refine ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutRest.trans hOutEq1, hInvF⟩
  | _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Multi-output W-strip progress invariant: every logical output `j` already matches on all
    columns `col < w0`, and every logical output `j < curOi` also matches on `[w0, w1)`. -/
private def WOutputsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnvFull : DagEnv) (w0 w1 curOi : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (j : Fin allOuts.size) (t : Tensor UInt16 allOuts[j].dims),
      lookupDagVal vEnvFull allOuts[j].id = some ⟨allOuts[j].dims, t⟩ →
      ∀ (ch : Fin allOuts[j].dims.c) (r : Fin allOuts[j].dims.h) (col : Fin allOuts[j].dims.w),
        (col.val < w0 ∨ (j.val < curOi ∧ col.val < w1)) →
        elemAt allOuts[j].dims (packedOutOffset allOuts j.val) y ch r col = some (t ch r col)

private theorem lookupLoc_mem_ws {loc : LiveLocMap} {v : ValueId} {reg : MemRegion}
    {d : TensorDims} {n : Bool} (h : lookupLoc loc v = some (reg, d, n)) :
    (v, reg, d, n) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, rk, dk, nk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain rfl : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl⟩; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem dagVal_sigma_app {d1 d2 : TensorDims} {curW : Nat} (hd : d1 = d2)
    {t1 : Tensor UInt16 { d1 with w := curW }} {t2 : Tensor UInt16 { d2 with w := curW }}
    (hS : (⟨{ d1 with w := curW }, t1⟩ : DagVal) = ⟨{ d2 with w := curW }, t2⟩)
    (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin curW) :
    t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ x' = t2 c' r' x' := by
  subst hd; have := eq_of_heq (Sigma.mk.inj hS).2; subst this; rfl

private theorem validateWStitchTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    {allOuts : Array DagAneOutput} {vEnvFull vEnvStrip : DagEnv}
    (hAllOutsH : ∀ oi : Fin allOuts.size, allOuts[oi].dims.h = 1 ∧ allOuts[oi].dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip) :
    ∀ {oi taskId nextTaskId : Nat} {remOuts : List DagAneOutput}
      {tasks remTasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnvStrip loc st →
      WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st →
      validateWStitchTasks info out0 allOuts w0 (w1 - w0) oi remOuts taskId tasks loc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        WOutputsMatch out0 allOuts vEnvFull w0 w1 allOuts.size stFinal
  | oi, _, _, [], _, _, _, st, hLen, _, _, hOutM, hVal => by
    cases hVal; obtain rfl : oi = allOuts.size := by simp at hLen; exact hLen
    exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | oi, taskId, nextTaskId, outSpec :: restOuts, task :: restTasks, remTasks, loc, st,
      hLen, hIdxEq, hInv, hOutM, hVal => by
    unfold validateWStitchTasks at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocOut, hVal1⟩ := ex_bind_some_ws hVal
    obtain ⟨hDimsEq, hVal2⟩ := ex_bind_guard_ws hVal1
    have hDimsEq : srcD = { outSpec.dims with w := w1 - w0 } := of_decide_eq_true hDimsEq
    subst hDimsEq
    obtain ⟨hNormOk, hVal3⟩ := ex_bind_guard_ws hVal2
    obtain ⟨⟨dst, stages⟩, hCopy, hVal4⟩ := ex_bind_ws hVal3; dsimp only at hVal4
    obtain ⟨hEquiv, hVal5⟩ := ex_bind_guard_ws hVal4
    obtain ⟨_, hDisjAll, hVal6⟩ := ex_bind_ws hVal5
    obtain ⟨_, hStageAll, hRestVal⟩ := ex_bind_ws hVal6
    have hOiLt : oi < allOuts.size := by simp at hLen; omega
    have hSpecEq : outSpec = allOuts[oi] := by have h0 := hIdxEq 0 (by simp); simpa using h0
    have ⟨hOutH, hOutW⟩ : outSpec.dims.h = 1 ∧ outSpec.dims.w = wFull := by
      rw [hSpecEq]; exact hAllOutsH ⟨oi, hOiLt⟩
    have ⟨hSrcV, tStrip, htStripLu, hSrcM, hSrcN⟩ :=
      hInv.2 outSpec.id srcReg { outSpec.dims with w := w1 - w0 } srcNorm (lookupLoc_mem_ws hLocOut)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hSrcV.1, hSrcV.2.1, hSrcV.2.2.1⟩ (hSrcN hNormOk) hInv.1 hSrcM hCopy
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hInv1 : LiveStateMatch out0 vEnvStrip loc' st1 := by
      refine ⟨hOuts1, fun v r d n hm => ?_⟩
      have hmLoc : (v, r, d, n) ∈ loc := by
        dsimp only [loc'] at hm; split at hm
        · exact hm
        · exact (List.mem_filter.mp hm).1
      have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hmLoc
      exact ⟨hrv, tv, htvLu,
        hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hmLoc)
          (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
    rcases hOutM with ⟨y, hy, hOutCells⟩
    rcases hOuts1 with ⟨y1, hy1⟩
    have hOutM1 : WOutputsMatch out0 allOuts vEnvFull w0 w1 (oi + 1) st1 := by
      refine ⟨y1, hy1, fun j tj htjLu ch r col hColCond => ?_⟩
      have ⟨hjH, hjW⟩ := hAllOutsH j
      have hr0 : r.val = 0 := by omega
      have hEvenB : (packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val) % 2 = 0 := by
        have := packedOutOffset_dvd_64 allOuts j.val
        have := surfOffset_even_ws allOuts[j].dims ch.val r.val col.val; omega
      by_cases hjEq : j.val = oi
      · let oiFin : Fin allOuts.size := ⟨oi, hOiLt⟩
        obtain rfl : j = oiFin := Fin.ext hjEq
        have hDimEq : allOuts[oiFin].dims = outSpec.dims := by
          simpa [oiFin] using congrArg DagAneOutput.dims hSpecEq.symm
        by_cases hLt0 : col.val < w0
        · have ⟨hCoord, hRow⟩ := outputWStrip_outside_col (out0 := out0) (d := outSpec.dims)
            (ch := ch.val) (col := col.val)
            hOutH hw032 hw01 (by omega) (by rw [hOutW]; exact hTail32)
            hDstV hEquiv (by rw [← hDimEq]; exact ch.isLt) (by rw [← hDimEq]; exact col.isLt) (Or.inl hLt0)
          have hBEq : packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val =
              packedOutOffset allOuts oi + surfOffset outSpec.dims ch.val 0 col.val := by
            rw [hr0]; exact congrArg (fun d => packedOutOffset allOuts oi + surfOffset d ch.val 0 col.val) hDimEq
          have hPres := hOutPres1.2.2 y y1 hy hy1 _ hEvenB
          rw [hBEq] at hPres
          unfold elemAt; rw [hBEq, hPres (by simpa [hOutH] using hCoord) (by simpa [hOutH] using hRow), ← hBEq]
          exact hOutCells oiFin tj htjLu ch r col (Or.inl hLt0)
        · have hColLt1 : col.val < w1 := by rcases hColCond with h | ⟨_, h⟩ <;> omega
          rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM1 with ⟨bufOut, hReadOut, hElemsOut⟩
          simp only [outputWStripSurfRegionAt, ProgState.readBuf, hy1, beq_self_eq_true,
            Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
          subst hReadOut
          obtain ⟨_, hWFullJ, hStripLu'⟩ := hSliceM allOuts[oiFin].id allOuts[oiFin].dims tj htjLu
          rw [show outSpec.id = allOuts[oiFin].id by simpa [oiFin] using congrArg DagAneOutput.id hSpecEq] at htStripLu
          have hSigEq := Option.some.inj (htStripLu.symm.trans hStripLu')
          have hOffEq : (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0).port.offset
              ch.val r.val (col.val - w0) =
              packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val := by
            simp only [outputWStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq, hr0, Nat.zero_mul, Nat.add_zero]
            omega
          unfold elemAt
          rw [← hOffEq, hElemsOut ⟨ch.val, hDimEq ▸ ch.isLt⟩ ⟨r.val, hDimEq ▸ r.isLt⟩ ⟨col.val - w0, by dsimp only; omega⟩,
              dagVal_sigma_app hDimEq.symm hSigEq ch r ⟨col.val - w0, by omega⟩]
          dsimp only [sliceTensorW]; congr 2; apply Fin.ext; dsimp only; omega
      · have hOutSlot :
            packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val < packedOutOffset allOuts oi ∨
            packedOutOffset allOuts oi + surfSpan outSpec.dims ≤
              packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val := by
          have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
          simp only [Fin.getElem_fin] at hOffLt ⊢
          by_cases hjLt : j.val < oi
          · left; have := packedOutOffset_slot_le (outs := allOuts) hjLt (by omega); omega
          · right; have hLe := packedOutOffset_slot_le (outs := allOuts) (show oi < j.val by omega) (by omega)
            rw [← hSpecEq] at hLe; omega
        have ⟨hCoord, hRow⟩ := outputWStrip_outside_slot (out0 := out0) (d := outSpec.dims)
          hOutH hw032 hw01 (by omega) hDstV hEquiv hOutSlot
        unfold elemAt
        rw [hOutPres1.2.2 y y1 hy hy1 _ hEvenB (by simpa [hOutH] using hCoord) (by simpa [hOutH] using hRow)]
        exact hOutCells j tj htjLu ch r col (by rcases hColCond with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr ⟨by omega, h⟩)
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hw032 hw01 hw1 hTail32 hAllOutsH hSliceM (by simp at hLen; omega)
        (fun k hk => by
          have hk1 := hIdxEq (k + 1) (by simp; omega)
          simpa [show oi + (k + 1) = oi + 1 + k by omega] using hk1)
        hInv1 hOutM1 hRestVal
    exact ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutF⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Synchronized `lookupDagVal` / `lookupShape` characterization across `List.ofFn` tables
    sharing the same key sequence. -/
private theorem lookup_ofFn_sync {n : Nat} (k : Fin n → ValueId)
    (val1 val2 : Fin n → DagVal) (sh : Fin n → TensorDims) (v : ValueId) :
    (lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = none ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = none ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = none) ∨
    ∃ i : Fin n, k i = v ∧
     lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = some (val1 i) ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = some (val2 i) ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = some (sh i) := by
  induction n with
  | zero => left; simp [List.ofFn, lookupDagVal, lookupShape]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, lookupDagVal, lookupDagVal, lookupShape]
    by_cases hEq : k 0 == v
    · right; refine ⟨0, beq_iff_eq.mp hEq, by simp [hEq], by simp [hEq], by simp [hEq]⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      rcases ih (fun i => k i.succ) (fun i => val1 i.succ) (fun i => val2 i.succ) (fun i => sh i.succ) with
        hNone | ⟨i, hki, h1, h2, h3⟩
      · exact Or.inl hNone
      · exact Or.inr ⟨i.succ, hki, h1, h2, h3⟩

private theorem dagInputShapeEnv_toList_ofFn (desc : MultiDagAneDesc) :
    dagInputShapeEnv desc.inputs.toList = List.ofFn fun i : Fin desc.inputs.size => (desc.inputs[i].id, desc.inputs[i].dims) := by
  have haux : ∀ (l : List DagAneInput), dagInputShapeEnv l = l.map fun inp => (inp.id, inp.dims) := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
  rw [haux]; apply List.ext_getElem <;> simp

private theorem initMultiDagEnv_shapesMatch_ws (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  intro v d hl
  rw [dagInputShapeEnv_toList_ofFn] at hl
  rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => desc.inputs[i].id)
      (fun i => ⟨desc.inputs[i].dims, xs i⟩) (fun i => ⟨desc.inputs[i].dims, xs i⟩)
      (fun i => desc.inputs[i].dims) v with ⟨_, _, hN⟩ | ⟨i, _, h1, _, h3⟩
  · rw [hN] at hl; cases hl
  · rw [h3, Option.some.injEq] at hl; subst hl; exact ⟨xs i, h1⟩

private theorem validateWStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {inPairs : List (ValidatedSurface × DagAneInput)}
    {lastUse : ValueId → Nat} {wFull stripW sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvNormOut : DagEnv}
    (hStripWPos : 0 < stripW) (hStripW32 : stripW % 32 = 0)
    (hSCountEq : sCount = ceilDiv wFull stripW)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = wFull)
    (hAllOutsH : ∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = wFull)
    (hEligAll : ∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible wFull nd = .ok ())
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvNorm : evalDagNodes (initMultiDagEnv desc (fun i ch r col => neNorm (xs i ch r col)))
      desc.nodes.toList = some vEnvNormOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      WInputsMatch wFull (initMultiDagEnv desc xs) inPairs st →
      WOutputsMatch out0 desc.outputs vEnvNormOut (min wFull (s * stripW)) (min wFull (s * stripW)) 0 st →
      validateWStripLoop hwx info out0 desc inPairs lastUse wFull stripW sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        WOutputsMatch out0 desc.outputs vEnvNormOut
          (min wFull (sCount * stripW)) (min wFull (sCount * stripW)) 0 stFinal
  | 0, s, _, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateWStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ws hLoop
    obtain rfl : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    have hMinEq : min wFull (s * stripW) = min wFull (sCount * stripW) := by
      have := hSCountEq ▸ ceilDiv_mul_ge_ws (a := wFull) hStripWPos
      have := Nat.mul_le_mul_right stripW hsGe; omega
    rw [hMinEq] at hOutM; exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, taskId, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    unfold validateWStripLoop at hLoop; simp only [show ¬(s ≥ sCount) by omega, ↓reduceIte] at hLoop
    obtain ⟨hBandOk, hLoop1⟩ := ex_bind_guard_ws hLoop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨locAfterSlice, afterSliceId, afterSliceTasks⟩, hSliceVal, hLoop2⟩ := ex_bind_ws hLoop1
    dsimp only at hLoop2
    obtain ⟨⟨afterStitchId, remTasks⟩, hStepsVal, hRestLoop⟩ := ex_bind_ws hLoop2
    dsimp only at hRestLoop
    let w0 := (stripOutBand wFull stripW s).1
    let w1 := (stripOutBand wFull stripW s).2
    have hw01 : w0 < w1 := hBandOk.1
    have hw1Le : w1 ≤ wFull := hBandOk.2
    have hw032 : w0 % 32 = 0 := by show (s * stripW) % 32 = 0; rw [Nat.mul_mod, hStripW32]; simp
    have hTail32 : w1 < wFull → (w1 - w0) % 32 = 0 := fun hlt => by
      change min wFull (s * stripW + stripW) < wFull at hlt
      have : w1 - w0 = stripW := by change min wFull (s * stripW + stripW) - s * stripW = stripW; omega
      rw [this]; exact hStripW32
    let xsNorm : desc.Inputs := fun i ch r col => neNorm (xs i ch r col)
    let hInHW : ∀ i : Fin desc.inputs.size, desc.inputs[i].dims.h = 1 ∧ desc.inputs[i].dims.w = wFull :=
      fun i => hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)
    let vEnvStrip0 : DagEnv := List.ofFn fun i : Fin desc.inputs.size =>
      (desc.inputs[i].id, ⟨{ desc.inputs[i].dims with w := w1 - w0 },
        sliceTensorW desc.inputs[i].dims (xsNorm i) w0 w1 ((hInHW i).2.symm ▸ hw1Le)⟩)
    -- Synchronized lookup properties on `initMultiDagEnv` and `vEnvStrip0`
    have hSliceNorm : ∀ v d t, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ →
        (hdw : d.w = wFull) →
        lookupDagVal vEnvStrip0 v =
          some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hw1Le) ch r dx)⟩ := by
      intro v d t hl
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => desc.inputs[i].id)
          (fun i => ⟨desc.inputs[i].dims, xs i⟩)
          (fun i => ⟨{ desc.inputs[i].dims with w := w1 - w0 }, sliceTensorW _ (xsNorm i) w0 w1 ((hInHW i).2.symm ▸ hw1Le)⟩)
          (fun i => desc.inputs[i].dims) v with ⟨hN, _, _⟩ | ⟨i, _, h1, h2, _⟩
      · rw [initMultiDagEnv, hN] at hl; cases hl
      · rw [initMultiDagEnv, h1, Option.some.injEq] at hl; cases hl; intro _; exact h2
    have hSliceMatch0 : WEnvSliceMatch wFull w0 w1 hw1Le (initMultiDagEnv desc xsNorm) vEnvStrip0 := by
      intro v d t hl
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => desc.inputs[i].id)
          (fun i => ⟨desc.inputs[i].dims, xsNorm i⟩)
          (fun i => ⟨{ desc.inputs[i].dims with w := w1 - w0 }, sliceTensorW _ (xsNorm i) w0 w1 ((hInHW i).2.symm ▸ hw1Le)⟩)
          (fun i => desc.inputs[i].dims) v with ⟨hN, _, _⟩ | ⟨i, _, h1, h2, _⟩
      · rw [initMultiDagEnv, hN] at hl; cases hl
      · rw [initMultiDagEnv, h1, Option.some.injEq] at hl; cases hl
        exact ⟨(hInHW i).1, (hInHW i).2, h2⟩
    have hDomStrip0 : ∀ k, (lookupDagVal vEnvStrip0 k).isSome =
        (lookupShape (stripShapeEnvW (w1 - w0) (dagInputShapeEnv desc.inputs.toList)) k).isSome := by
      intro k; rw [lookupShape_stripShapeEnvW, dagInputShapeEnv_toList_ofFn]
      dsimp only [vEnvStrip0]
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => desc.inputs[i].id)
          (fun i => ⟨{ desc.inputs[i].dims with w := w1 - w0 }, sliceTensorW _ (xsNorm i) w0 w1 ((hInHW i).2.symm ▸ hw1Le)⟩)
          (fun i => ⟨desc.inputs[i].dims, xsNorm i⟩)
          (fun i => desc.inputs[i].dims) k with ⟨hN1, _, hN3⟩ | ⟨_, _, h1, _, h3⟩
      · rw [hN1, hN3]; rfl
      · rw [h1, h3]; rfl
    -- Step 1: `validateWSliceTasks_sound`
    have hInv0 : LiveStateMatch out0 vEnvStrip0 [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, fun _ _ _ _ hm => nomatch hm⟩
    obtain ⟨stAfterSlice, tsSlice, hSplitSlice, hAfterSliceId, hRunSlice, hInSlice, hOutSlice, hInvAfterSlice⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hw01 hw1Le hSliceNorm hInM hInv0 hSliceVal
    -- Step 2: `validateDagStepsWithCont_sound` (with `forbidOutputSurf = true`)
    have hNodesVStrip := dagNodesValid_stripNodeW (wFull := wFull) (curW := w1 - w0) (by omega) hNodesV hEligAll
    obtain ⟨vEnvStripF, stAfterNodes, tsNodes, _, _, _,
        hSplitNodes, hAfterNodesId, hEvStrip, hRunNodes, hInvAfterNodes, hContVal, hInNodes, hOutNodes⟩ :=
      validateDagStepsWithCont_sound (forbidOutputSurf := true) hNodesVStrip hDomStrip0 hInvAfterSlice hStepsVal
    obtain ⟨vEnvStripF', hEvStrip', hSliceMatchF⟩ :=
      evalDagNodes_stripNodeW hw01 hw1Le hEligAll hSliceMatch0 hEvNorm
    obtain rfl : vEnvStripF = vEnvStripF' := Option.some.inj (hEvStrip.symm.trans hEvStrip')
    -- Step 3: `validateWStitchTasks_sound`
    obtain ⟨_, _, hStitchVal⟩ := ex_bind_ws hContVal
    have hMinPrev : min wFull (s * stripW) = w0 :=
      Nat.min_eq_right (Nat.le_of_lt (stripOutBand_lt_full_ws hStripWPos (hSCountEq ▸ hsLt)))
    have hOutMNodes : WOutputsMatch out0 desc.outputs vEnvNormOut w0 w1 0 stAfterNodes := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, by rw [hOutNodes rfl, hOutSlice, hy], fun j tj hLu ch r col hCond => ?_⟩
      rcases hCond with hLt0 | ⟨hLt0', _⟩
      · exact hCells j tj hLu ch r col (Or.inl (by rw [hMinPrev]; exact hLt0))
      · omega
    obtain ⟨stAfterStitch, tsStitch, hSplitStitch, hAfterStitchId, hRunStitch, hInStitch, hOutAfterStitch⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hw032 hw01 hw1Le hTail32 hAllOutsH hSliceMatchF
        (by simp) (fun _ _ => by simp) hInvAfterNodes hOutMNodes hStitchVal
    -- Step 4: Recurse on strip `s + 1`
    have hInNext : WInputsMatch wFull (initMultiDagEnv desc xs) inPairs stAfterStitch := fun surf inp hm => by
      obtain ⟨hc, hh, hw, t, hl, hr⟩ := hInM surf inp hm
      exact ⟨hc, hh, hw, t, hl, by simpa [ProgState.readBuf, hInStitch, hInNodes, hInSlice] using hr⟩
    have hMinNext : min wFull ((s + 1) * stripW) = w1 := by rw [Nat.add_mul, Nat.one_mul]; rfl
    have hOutNext : WOutputsMatch out0 desc.outputs vEnvNormOut
        (min wFull ((s + 1) * stripW)) (min wFull ((s + 1) * stripW)) 0 stAfterStitch := by
      rcases hOutAfterStitch with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun j tj hLu ch r col hCond =>
        hCells' j tj hLu ch r col (Or.inr ⟨j.isLt, by rw [hMinNext] at hCond; rcases hCond with h | ⟨_, h⟩ <;> exact h⟩)⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateWStripLoop_sound hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
        hNodesV hEvNorm rem (s + 1) afterStitchId remTasks stAfterStitch (by omega)
        hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [show tasks = tsSlice ++ (tsNodes ++ (tsStitch ++ remTasks)) by rw [hSplitSlice, hSplitNodes, hSplitStitch],
        runTasksFrom_append_dag, hRunSlice]
    simp only [bind, Except.bind, ← hAfterSliceId]
    rw [runTasksFrom_append_dag, hRunNodes]
    simp only [bind, Except.bind, ← hAfterNodesId]
    rw [runTasksFrom_append_dag, hRunStitch]
    simp only [bind, Except.bind, ← hAfterStitchId]
    exact hRunRest

-- ============================================================================
-- 8. Top-Level W-Strip Soundness Theorems
-- ============================================================================

private theorem wStrip_init_inputs_match
    {info : HwxInfo} {desc : MultiDagAneDesc} {xs : desc.Inputs} {wFull : Nat}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (desc.inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = wFull) :
    WInputsMatch wFull (initMultiDagEnv desc xs)
      ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] } := by
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [MultiDagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  intro s ⟨vIn, dIn⟩ hm
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j : Fin desc.inputs.size => desc.inputs[j]) xs
      (by rw [Array.length_toList]; exact hInSz) (hInpToList ▸ hm)
  have hPosI := hInPos desc.inputs[i] (Array.getElem_mem_toList i.isLt)
  have hHWI := hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)
  have hEnvNd : ((initMultiDagEnv desc xs).map Prod.fst).Nodup := by
    rw [show (initMultiDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) by
      apply List.ext_getElem <;> simp [initMultiDagEnv]]
    exact hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) =
      .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
    have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
        (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
      apply List.ext_getElem <;> simp
    have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
      cases a; simp
    dsimp only [ProgState.readBuf]
    rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  have hInpEq : ({ id := vIn, dims := dIn } : DagAneInput) = desc.inputs[i] := by
    cases hDi : desc.inputs[i]; simp [hDi] at hd hid; simp [hd, hid]
  rw [hInpEq]
  exact ⟨hPosI.1, hHWI.1, hHWI.2, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem wStrip_init_norm_rel
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hNonNaN : ∀ (ii : Fin desc.inputs.size)
      (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h)
      (col : Fin desc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) :
    WEnvNormRel (dagInputShapeEnv desc.inputs.toList)
      (initMultiDagEnv desc xs)
      (initMultiDagEnv desc (fun i ch r col => neNorm (xs i ch r col))) := by
  intro v d t1 hl
  rw [dagInputShapeEnv_toList_ofFn]
  rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => desc.inputs[i].id)
      (fun i => ⟨desc.inputs[i].dims, xs i⟩)
      (fun i => ⟨desc.inputs[i].dims, fun ch r col => neNorm (xs i ch r col)⟩)
      (fun i => desc.inputs[i].dims) v with ⟨hN, _, _⟩ | ⟨i, _, h1, h2, h3⟩
  · rw [initMultiDagEnv, hN] at hl; cases hl
  · rw [initMultiDagEnv, h1, Option.some.injEq] at hl; cases hl
    exact ⟨_, h2, (fun hContra => by rw [h3] at hContra; cases hContra), fun ch r col => Or.inr ⟨hNonNaN i ch r col, rfl⟩⟩

private theorem wStrip_runProgram_of_runTasksFrom
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {inputs : Array (Machine.Surface UInt16)} {out0 : ValidatedSurface}
    {y : Machine.Surface UInt16} {stFinal : ProgState}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : inputs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info inputs = .ok #[y] := by
  unfold Machine.runProgram
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hRunAll]; simp only [hyEq, Array.map_singleton]

private theorem ex_bind_ite_ws {ε α β : Type} {c : Prop} [Decidable c]
    {x y : Except ε α} {f : α → Except ε β} {b : β}
    (h : (if c then x >>= f else y >>= f) = .ok b) : ∃ a, f a = .ok b := by
  split at h <;> (obtain ⟨a, _, hf⟩ := ex_bind_ws h; exact ⟨a, hf⟩)

private theorem wStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool}
    {desc : MultiDagAneDesc}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface),
      0 < aneOut.stripHeight ∧
      aneOut.stripHeight % 32 = 0 ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.w aneOut.stripHeight ∧
      (∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = out0Spec.dims.w) ∧
      (∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = out0Spec.dims.w) ∧
      (∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible out0Spec.dims.w nd = .ok ()) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      (∀ (s : ValidatedSurface) (inp : DagAneInput),
        (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList →
        s.span.toNat = surfSpan inp.dims) ∧
      validateWStripLoop hwx info out0 desc
        ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)
        (lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size)
        out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateWStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨_, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hStripWOk, hVal⟩ := ex_bind_guard_ws hVal
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStripWOk
  obtain ⟨_, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨out0Spec, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hSCountEqB, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨_, hInsLoop, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hOutsLoop, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hNodesLoop, hVal⟩ := ex_bind_ws hVal
  obtain ⟨text, hSlice, hVal⟩ := ex_bind_ws hVal
  obtain ⟨tasks, hDecode, hVal⟩ := ex_bind_ws hVal
  obtain ⟨hTGe, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hInSz, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hOutSz, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hInNdB, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨hOutNdB, hVal⟩ := ex_bind_guard_ws hVal
  obtain ⟨out0, hOut0, hVal⟩ := ex_bind_some_ws hVal
  dsimp only at hVal
  obtain ⟨_, hVal⟩ := ex_bind_ite_ws hVal
  obtain ⟨_, hSpanLoop, hLoop⟩ := ex_bind_ws hVal
  rw [← Array.forIn_toList] at hInsLoop hOutsLoop hNodesLoop
  have hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = out0Spec.dims.w := fun inp hm => by
    have := guardOk_ws (forIn_list_do_ws hInsLoop inp hm); simpa [Bool.and_eq_true, beq_iff_eq] using this
  have hAllOutsH : ∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = out0Spec.dims.w := fun oi => by
    have := guardOk_ws (forIn_list_do_ws hOutsLoop desc.outputs[oi] (Array.getElem_mem_toList oi.isLt))
    simpa [Bool.and_eq_true, beq_iff_eq] using this
  have hSpans : ∀ (s : ValidatedSurface) (inp : DagAneInput),
      (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList →
      s.span.toNat = surfSpan inp.dims := fun s inp hm =>
    beq_iff_eq.mp (guardOk_ws (forIn_list_do_ws hSpanLoop (s, inp) hm))
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    have hOutSz := beq_iff_eq.mp hOutSz
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => simp [h] at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => simp [h] at hOutSz
  exact ⟨out0Spec, text, tasks, out0, hStripWOk.1, hStripWOk.2, beq_iff_eq.mp hSCountEqB,
    hAllInsH, hAllOutsH, forIn_list_do_ws hNodesLoop, hSlice, hDecode, by simpa using hTGe,
    beq_iff_eq.mp hInSz, hOutsEq, hInNdB, hOutNdB, hSpans, hLoop⟩

/-- Reusable Translation Validator soundness theorem for W/sequence-stripped (`stripAxis = 3`)
    multi-output DAGs (`validateWStripDagHwx`), under the non-NaN input precondition required by
    `w_slice` (`neNorm`). -/
theorem validateWStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hNonNaN : ∀ (ii : Fin desc.inputs.size)
      (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h) (col : Fin desc.inputs[ii].dims.w),
      isF16NaN (xs ii ch r col) = false) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  obtain ⟨out0Spec, text, tasks, out0, hStripWPos, hStripW32, hSCountEq,
    hAllInsH, hAllOutsH, hEligAll, hSlice, hDecode, hTGe, hInSz, hOutsEq,
    hInNdB, hOutNdB, hSpans, hLoop⟩ := wStrip_unpack_header hDesc hVal
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
      rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
    have hSp := hSpans _ _ (by
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]'(by omega)) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ)
    simp [MultiDagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨vEnvRawOut, hEvRaw, hShapesRaw⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch_ws desc xs) hNodesV
  obtain ⟨vEnvNormOut, hEvNorm, hRelFinal⟩ :=
    evalDagNodes_wStrip_neNorm hEligAll (wStrip_init_norm_rel hNonNaN) hEvRaw
  have hOutM0 : WOutputsMatch out0 desc.outputs vEnvNormOut
      (min out0Spec.dims.w (0 * aneOut.stripHeight))
      (min out0Spec.dims.w (0 * aneOut.stripHeight)) 0 st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq],
      fun _ _ _ _ _ _ hCond => by rcases hCond with h | ⟨h, _⟩ <;> simp at h⟩
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllCols⟩⟩ :=
    validateWStripLoop_sound hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
      hNodesV hEvNorm aneOut.stripCount 0 0 tasks.toList st0 (by omega)
      (wStrip_init_inputs_match hInSz hInNdList hIdNd hInPos hAllInsH) hOutM0 hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge_ws hStripWPos)] at hAllCols
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · exact wStrip_runProgram_of_runTasksFrom hSlice hDecode hTGe hInNdB hOutNdB
      (by simp [MultiDagAneDesc.inputSurfaces, hInSz]) hAllSurfSize hRunAll hyEq
  · have ⟨hOutNone0, hOutShape⟩ := hOutsSpec desc.outputs[oi] (Array.getElem_mem_toList oi.isLt)
    obtain ⟨tRaw, htRawLu⟩ := hShapesRaw desc.outputs[oi].id desc.outputs[oi].dims hOutShape
    obtain ⟨tNorm, htNormLu, htEqOfNone, _⟩ := hRelFinal desc.outputs[oi].id desc.outputs[oi].dims tRaw htRawLu
    obtain rfl : tNorm = tRaw := htEqOfNone hOutNone0
    have hEvalEq : desc.evalTensor xs oi = some tNorm := by
      unfold MultiDagAneDesc.evalTensor; rw [hEvRaw]; dsimp only; rw [htRawLu]; simp
    rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = tNorm by unfold MultiDagAneDesc.eval; simp [hEvalEq]]
    exact hAllCols oi tNorm htNormLu ch r col (Or.inl ((hAllOutsH oi).2 ▸ col.isLt))

/-- When `validateWStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateWStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateWStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateWStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

end Vane.Proofs
