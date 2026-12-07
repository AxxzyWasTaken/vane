module

public import Vane.Proofs.BackendDag.Core
import Vane.Proofs.ProofHelpers
import all Vane.Backend.ValidateDag

public section

/-!
# Soundness of Verified View Validators (`validateDagReshape`, `validateDagTranspose`, `validateDagMatmulTr`)

Proves single-task soundness of the three new `.neView` translation validators against
`Vane.Spec.Machine.stepNeView`:
- `validateDagReshape_sound` (both `applyNorm = false` requiring `srcNorm = true` and `applyNorm = true`)
- `validateDagTranspose_sound` (all 4D batch-1 permutations, both plain mode and T-mode including
  `planTransposeScratch`)
- `validateDagMatmulTr_sound` (batched `[heads, rows, cols] -> [heads, cols, rows]` in head-stacked CHW)
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact CPS Inversion & Arithmetic Helpers
-- ============================================================================

private theorem except_bind_elim {ε α β : Type} {P : Prop} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) (cont : ∀ a, x = .ok a → f a = .ok b → P) : P := by
  obtain ⟨a, hx, hf⟩ := except_bind_ok h; exact cont a hx hf

private theorem except_bind_2_elim {ε α₁ α₂ β : Type} {P : Prop}
    {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂} {k : α₁ → α₂ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; k x₁ x₂) = .ok b)
    (cont : ∀ x₁ x₂, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → k x₁ x₂ = .ok b → P) : P := by
  obtain ⟨x₁, x₂, h1, h2, hk⟩ := except_bind_2 h; exact cont x₁ x₂ h1 h2 hk

private theorem except_bind_3_elim {ε α₁ α₂ α₃ β : Type} {P : Prop}
    {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂} {m₃ : α₁ → α₂ → Except ε α₃}
    {k : α₁ → α₂ → α₃ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; k x₁ x₂ x₃) = .ok b)
    (cont : ∀ x₁ x₂ x₃, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → k x₁ x₂ x₃ = .ok b → P) : P := by
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, hk⟩ := except_bind_3 h; exact cont x₁ x₂ x₃ h1 h2 h3 hk

private theorem except_bind_4_elim {ε α₁ α₂ α₃ α₄ β : Type} {P : Prop}
    {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂} {m₃ : α₁ → α₂ → Except ε α₃} {m₄ : α₁ → α₂ → α₃ → Except ε α₄}
    {k : α₁ → α₂ → α₃ → α₄ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃; k x₁ x₂ x₃ x₄) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → m₄ x₁ x₂ x₃ = .ok x₄ →
      k x₁ x₂ x₃ x₄ = .ok b → P) : P := by
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, hk⟩ := except_bind_4 h; exact cont x₁ x₂ x₃ x₄ h1 h2 h3 h4 hk

private theorem except_bind_6_elim {ε α₁ α₂ α₃ α₄ α₅ α₆ β : Type} {P : Prop}
    {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂} {m₃ : α₁ → α₂ → Except ε α₃}
    {m₄ : α₁ → α₂ → α₃ → Except ε α₄} {m₅ : α₁ → α₂ → α₃ → α₄ → Except ε α₅}
    {m₆ : α₁ → α₂ → α₃ → α₄ → α₅ → Except ε α₆}
    {k : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃;
             let x₅ ← m₅ x₁ x₂ x₃ x₄; let x₆ ← m₆ x₁ x₂ x₃ x₄ x₅; k x₁ x₂ x₃ x₄ x₅ x₆) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄ x₅ x₆, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ →
      m₄ x₁ x₂ x₃ = .ok x₄ → m₅ x₁ x₂ x₃ x₄ = .ok x₅ → m₆ x₁ x₂ x₃ x₄ x₅ = .ok x₆ →
      k x₁ x₂ x₃ x₄ x₅ x₆ = .ok b → P) : P := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, h1, h2, h3, h4, h5, h6, hk⟩ := except_bind_6 h
  exact cont x₁ x₂ x₃ x₄ x₅ x₆ h1 h2 h3 h4 h5 h6 hk

private theorem requireNone_elim {α β : Type} {P : Prop} {o : Option α} {msg : α → String}
    {k : Unit → Except String β} {r : β} (h : (requireNone o msg >>= k) = .ok r)
    (cont : o = none → k () = .ok r → P) : P := by
  unfold requireNone at h; cases o with | some _ => cases h | none => exact cont rfl h

private theorem guardOk_elim {β : Type} {P : Prop} {c : Bool} {msg : String}
    {k : Unit → Except String β} {r : β} (h : (guardOk c msg >>= k) = .ok r)
    (cont : c = true → k () = .ok r → P) : P := by
  unfold guardOk at h; cases c with | false => cases h | true => exact cont rfl h

private theorem guardOk_3_elim {β : Type} {P : Prop} {c1 c2 c3 : Bool} {m1 m2 m3 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → k () = .ok r → P) : P := by
  apply guardOk_elim h; intro h1 h; apply guardOk_elim h; intro h2 h; exact guardOk_elim h (cont h1 h2)

private theorem guardOk_4_elim {β : Type} {P : Prop} {c1 c2 c3 c4 : Bool} {m1 m2 m3 m4 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => guardOk c4 m4 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → k () = .ok r → P) : P := by
  apply guardOk_elim h; intro h1 h; exact guardOk_3_elim h (cont h1)

private theorem guardOk_5_elim {β : Type} {P : Prop} {c1 c2 c3 c4 c5 : Bool} {m1 m2 m3 m4 m5 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ =>
          guardOk c4 m4 >>= fun _ => guardOk c5 m5 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → c5 = true → k () = .ok r → P) : P := by
  apply guardOk_elim h; intro h1 h; exact guardOk_4_elim h (cont h1)

private theorem ex_ite_elim {α : Type} {P : Prop} {c : Bool} {e : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then ((Except.error e : Except String Unit) >>= k) else k ()) = .ok r)
    (cont : c = false → k () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact cont rfl h

private theorem ex_ite2_elim {α : Type} {P : Prop} {c1 c2 : Bool} {e1 e2 : String}
    {k : Unit → Except String α} {r : α}
    (h : (if c1 = true then ((Except.error e1 : Except String Unit) >>= fun _ =>
            if c2 = true then ((Except.error e2 : Except String Unit) >>= k) else k ())
          else if c2 = true then ((Except.error e2 : Except String Unit) >>= k) else k ()) = .ok r)
    (cont : c1 = false → c2 = false → k () = .ok r → P) : P := by
  apply ex_ite_elim h; intro h1 h; exact ex_ite_elim h (cont h1)

private theorem ex_ite_prop_elim {α : Type} {P : Prop} {p : Prop} [Decidable p] {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if p then ((Except.error e : Except String Unit) >>= k) else k ()) = .ok r)
    (cont : ¬p → k () = .ok r → P) : P := by
  by_cases hp : p
  · simp [hp, bind, Except.bind] at h
  · simp only [hp, ↓reduceIte] at h; exact cont hp h

private theorem ite_branch_elim {α : Type} {P : Prop} {c : Bool} {t f : Except String α} {r : α}
    (h : (if c = true then t else f) = .ok r)
    (ht : c = true → t = .ok r → P) (hf : c = false → f = .ok r → P) : P := by
  cases c with | true => exact ht rfl h | false => exact hf rfl h

private theorem ite2_err_elim {α : Type} {P : Prop} {c1 c2 : Bool} {t1 t2 : Except String α} {e : String} {r : α}
    (h : (if c1 = true then t1 else if c2 = true then t2 else .error e) = .ok r)
    (ht1 : c1 = true → t1 = .ok r → P) (ht2 : c1 = false → c2 = true → t2 = .ok r → P) : P := by
  cases c1 with
  | true => exact ht1 rfl h
  | false => cases c2 with | true => exact ht2 rfl rfl h | false => cases h

private theorem elim_bool_ite_pair {P : Nat → Nat → Prop} {b : Bool} {x y : Nat}
    (h : P (if b = true then (x, y) else (y, x)).1 (if b = true then (x, y) else (y, x)).2) :
    P (if b = true then x else y) (if b = true then y else x) := by cases b <;> exact h

private theorem elim_bool_ite_pair_true {P : Nat → Nat → Prop} {b : Bool} {x y : Nat} (hb : b = true)
    (h : P (if b = true then (x, y) else (y, x)).1 (if b = true then (x, y) else (y, x)).2) :
    P x y := by cases hb; exact h

private theorem checkDisabledSrc2_ok {ws : Array DecodedWrite} (h : checkDisabledSrc2 ws = .ok ()) :
    ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
  intro s2 hs2; unfold checkDisabledSrc2 at h; rw [hs2] at h; exact beq_iff_eq.mp (guardOk_ok_dag h)

private theorem neView_tail_elim {P : Prop} {info : HwxInfo} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {batchN c h w outC outW th : Nat} {ctrl : NeViewCtrl}
    {dstRegExpr dstReg : MemRegion} {stages : List L2Range}
    (hTail : (do
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
      let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
      let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
      pure (dstRegExpr, srcStage?.toList ++ dstStage?.toList)) = .ok (dstReg, stages))
    (cont : ∀ srcStage? dstStage?,
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW = .ok () →
      Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? →
      Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? →
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?) = .ok () →
      dstReg = dstRegExpr → stages = srcStage?.toList ++ dstStage?.toList → P) : P := by
  apply except_bind_4_elim hTail; intro _ ss ds _ hDisj hSS hDS hL2 hPure
  cases hPure; exact cont ss ds hDisj hSS hDS hL2 rfl rfl

private theorem neView_tail_ite_elim {P : Prop} {info : HwxInfo} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {batchN c h w th : Nat} {ctrl : NeViewCtrl}
    {dstRegExpr dstReg : MemRegion} {stages : List L2Range}
    (hTail : (do
      let (outC, outW) := if ctrl.transposeCW = true then (w, c) else (c, w)
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
      let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
      let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
      pure (dstRegExpr, srcStage?.toList ++ dstStage?.toList)) = .ok (dstReg, stages))
    (cont : ∀ srcStage? dstStage?,
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst
        (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok () →
      Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? →
      Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? →
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w
        (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok () →
      dstReg = dstRegExpr → stages = srcStage?.toList ++ dstStage?.toList → P) : P := by
  apply neView_tail_elim hTail; intro ss ds hDisj hSS hDS hL2 hD hS
  exact cont ss ds
    (elim_bool_ite_pair (P := fun oc ow => Machine.checkNeViewSrcDstDisjoint src batchN c h w dst oc ow = .ok ()) hDisj)
    hSS hDS
    (elim_bool_ite_pair (P := fun oc ow => Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w oc ow ss ds) = .ok ()) hL2)
    hD hS

private theorem mod2_of_mod64 {n : Nat} (h : n % 64 = 0) : n % 2 = 0 := by
  rw [← Nat.mod_mod_of_dvd n ⟨32, rfl⟩, h]

private theorem two_mul_div_two {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by
  have hdm := Nat.div_add_mod n 2; rw [h, Nat.add_zero] at hdm; exact hdm

private theorem mul_mod_eq_zero {k s m : Nat} (hs : s % m = 0) : (k * s) % m = 0 := by
  rw [Nat.mul_mod, hs, Nat.mul_zero, Nat.zero_mod]

private theorem add_mod_eq_zero {a b m : Nat} (ha : a % m = 0) (hb : b % m = 0) : (a + b) % m = 0 := by
  rw [Nat.add_mod, ha, hb, Nat.add_zero, Nat.zero_mod]

private theorem mul2_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) (2 * a)) h1

private theorem mul2_lt_mul2 {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

private theorem div2_lt_of_lt_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) (hlt : a < b) : a / 2 < b / 2 :=
  Nat.lt_of_mul_lt_mul_left (by rw [two_mul_div_two ha, two_mul_div_two hb]; exact hlt)

private theorem nat_add_sub1_mul {a b : Nat} (ha : 0 < a) : b + (a - 1) * b = a * b := by
  cases a with | zero => exact absurd ha (Nat.lt_irrefl 0) | succ _ => simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_comm]

private theorem mul_eq_of_eq_one_or {n a b : Nat} (h : n = 1 ∨ a = b) : (n - 1) * a = (n - 1) * b := by
  rcases h with rfl | rfl <;> simp

private theorem coord_mul_eq_of_eq_one_or {i n a b : Nat} (hi : i < n) (h : n = 1 ∨ a = b) : i * a = i * b := by
  rcases h with rfl | rfl
  · cases Nat.lt_one_iff.mp hi; simp
  · rfl

private theorem stepNeView_eq_ok {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst
      (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w
      (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hWb : st.writeNeViewBuf dst batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w)
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) = .ok st') :
    Machine.stepNeView info ws st = .ok { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) } := by
  have hAllB : ((List.range batchN).all fun ni => (List.range c).all fun ch => (List.range h).all fun y =>
      (List.range w).all fun x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]; exact hAllRead
  have hP1 : (if ctrl.transposeCW = true then (w, c) else (c, w)).1 = (if ctrl.transposeCW = true then w else c) := by
    cases ctrl.transposeCW <;> rfl
  have hP2 : (if ctrl.transposeCW = true then (w, c) else (c, w)).2 = (if ctrl.transposeCW = true then c else w) := by
    cases ctrl.transposeCW <;> rfl
  unfold Machine.stepNeView
  simp only [hKnown, hDims, hTh, hCtrl, hDecSrc, hDecDst, hP1, hP2, hSrcDstDisj,
    hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllB, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb]
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
  | none => rfl
  | some s2 => simp only [checkDisabledSrc2_ok hSrc2 s2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

-- ============================================================================
-- 1. General 4D DMA `NeViewDstPort` Geometry & Write Lemmas
-- ============================================================================

private theorem alignUp64_add_mul64 (a m : Nat) (hm : m % 64 = 0) : alignUp (a + m) 64 = alignUp a 64 + m := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show (a + m) % 64 = a % 64 by rw [Nat.add_mod, hm, Nat.add_zero, Nat.mod_mod]]
  split; · rfl
  · exact Nat.add_right_comm a m (64 - a % 64)

private theorem alignUp64_eq_self_of_dvd {a : Nat} (hd : a % 64 = 0) : alignUp a 64 = a := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hd, ↓reduceIte]

private theorem ite_some_or {α : Type} {c : Bool} {a x : α} {k : Option α}
    (h : (if c = true then some a else k) = some x) : (c = true ∧ a = x) ∨ k = some x := by
  cases c with | true => cases h; exact Or.inl ⟨rfl, rfl⟩ | false => exact Or.inr h

private theorem neViewFindAxisOrder_ok {rowW n nSt outC cSt h hSt : Nat} {ord : NeViewAxisOrder}
    (hFind : neViewFindAxisOrder rowW n nSt outC cSt h hSt = some ord) :
    let (da, sa, db, sb, dc, sc) :=
      ({ target := .l2, base := 0, nStride := nSt, cStride := cSt, hStride := hSt,
         isL2 := false, axisOrder := ord } : NeViewDstPort).orderedAxes n outC h
    neViewAxisOrderOk rowW da sa db sb dc sc = true := by
  unfold neViewFindAxisOrder at hFind
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  rcases ite_some_or hFind with ⟨hc, rfl⟩ | hFind; · exact hc
  cases hFind

private theorem decodeNeViewDstPort_dma_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) (hDma : dst.isL2 = false) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    dst.base % 64 = 0 ∧ dst.hStride % 64 = 0 ∧ dst.cStride % 64 = 0 ∧ dst.nStride % 64 = 0 ∧
    dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true := by
  unfold decodeNeViewDstPort at hOk
  apply except_bind_3_elim hOk; clear hOk; intro _ mode _ _ _ _ hOk
  apply ex_ite_elim hOk; clear hOk; intro _ hOk
  generalize hOwc : (if transposeCW = true then (c, w) else (w, c)) = owc at hOk; rcases owc with ⟨outW, outC⟩
  apply ite2_err_elim hOk
  · clear hOk; intro _ hL2
    apply ex_ite2_elim hL2; clear hL2; intro _ _ hL2; apply except_bind_elim hL2; clear hL2; intro _ _ hL2
    apply ex_ite_elim hL2; clear hL2; intro _ hL2; apply except_bind_2_elim hL2; clear hL2; intro _ _ _ _ hL2
    apply ex_ite2_elim hL2; clear hL2; intro _ _ hL2; apply ex_ite_prop_elim hL2; clear hL2; intro _ hL2
    cases hL2; cases hDma
  · clear hOk; intro _ _ hDmaOk
    apply except_bind_elim hDmaOk; clear hDmaOk; intro _ _ hDmaOk
    apply ex_ite_elim hDmaOk; clear hDmaOk; intro _ hDmaOk
    dsimp -zeta only at hDmaOk; generalize ws.find? (·.byteAddr == regResBaseLo) = oLo at hDmaOk
    cases oLo with | none => cases hDmaOk | some wLo =>
    dsimp -zeta only at hDmaOk; generalize ws.find? (·.byteAddr == regResBaseHi) = oHi at hDmaOk
    cases oHi with | none => cases hDmaOk | some wHi =>
    dsimp -zeta only at hDmaOk; generalize wLo.barSlot = oSl at hDmaOk
    cases oSl with | none => cases hDmaOk | some slot =>
    apply ex_ite2_elim hDmaOk; clear hDmaOk; intro _ hBaseModB hDmaOk
    have hBaseMod : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := bne_eq_false_iff_eq.mp hBaseModB
    apply except_bind_4_elim hDmaOk; clear hDmaOk; intro hSt cSt _ nSt hHStOk hCStOk _ hNStOk hDmaOk
    dsimp only at hDmaOk
    generalize hFind : neViewFindAxisOrder (alignUp (2 * outW) 64) batchN nSt outC cSt h hSt = oOrd at hDmaOk
    cases oOrd with | none => cases hDmaOk | some ord =>
    dsimp -zeta only at hDmaOk; apply except_bind_elim hDmaOk; clear hDmaOk; intro bt _ hBt
    have hAx := neViewFindAxisOrder_ok hFind
    have hDstEq : dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        dst.hStride = hSt ∧ dst.cStride = cSt ∧ dst.nStride = nSt ∧ dst.axisOrder = ord ∧
        dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) := by
      cases bt with
      | surface _ =>
        apply ex_ite_elim hBt; clear hBt; intro _ hBt; apply ex_ite_prop_elim hBt; clear hBt; intro _ hBt
        apply ex_ite_prop_elim hBt; clear hBt; intro _ hBt; cases hBt
        exact ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), (fun _ _ h => by cases h)⟩
      | scratch _ =>
        apply ex_ite_elim hBt; clear hBt; intro _ hBt; apply ex_ite_prop_elim hBt; clear hBt; intro _ hBt
        apply ex_ite_prop_elim hBt; clear hBt; intro _ hBt; cases hBt
        exact ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), (fun _ _ h => by cases h)⟩
      | kernel _ => cases hBt
      | configZero => cases hBt
    clear hBt hFind; rcases hDstEq with ⟨hB, hH, hC, hN, hO, hNL2, hNIn⟩
    refine ⟨hB ▸ hBaseMod, hH ▸ decodeNeViewDmaStride_dvd_dag hHStOk, hC ▸ decodeNeViewDmaStride_dvd_dag hCStOk,
      hN ▸ decodeNeViewDmaStride_dvd_dag hNStOk, hNL2, hNIn, ?_⟩
    clear hHStOk hCStOk hNStOk hBaseMod hBaseModB hDma
    cases transposeCW <;> (cases hOwc; rw [hO, hH, hC, hN]; exact hAx)

private theorem decodeAxis_encode {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) : decodeAxis d s (v * s + rem) = (v, rem) := by
  unfold decodeAxis; by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    rcases div_mod_linear (a := v) (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd))) with ⟨hdv, hmd⟩
    rw [hdv, hmd]
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]

private theorem axis_bound_lt {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) :
    v * s + rem < (if d > 1 then d * s else bound) := by
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    have h1 := Nat.add_lt_add_left (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd))) (v * s)
    rw [← Nat.succ_mul] at h1; exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right s hv)
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]
    exact hrem

private theorem decode3Axes_encode {rowW da sa db sb dc sc va vb vc xb : Nat}
    (hAx : neViewAxisOrderOk rowW da sa db sb dc sc = true)
    (hva : va < da) (hvb : vb < db) (hvc : vc < dc) (hxb : xb < rowW) :
    decode3Axes da sa db sb dc sc (vc * sc + vb * sb + va * sa + xb) = (vc, vb, va, xb) := by
  unfold neViewAxisOrderOk at hAx; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAx
  rcases hAx with ⟨⟨hOkA, hOkB⟩, hOkC⟩
  have h1 := axis_bound_lt hOkA hva hxb; have h2 := axis_bound_lt hOkB hvb h1
  unfold decode3Axes
  rw [Nat.add_assoc (vc * sc + vb * sb), Nat.add_assoc (vc * sc), decodeAxis_encode hOkC hvc h2]
  dsimp only; rw [decodeAxis_encode hOkB hvb h1]; dsimp only; rw [decodeAxis_encode hOkA hva hxb]

private theorem decodeAxis_reconstruct (d s rem : Nat) : (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
  unfold decodeAxis; by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]; rw [Nat.mul_comm, Nat.div_add_mod]
  · simp only [hd, ↓reduceIte, Nat.zero_mul, Nat.zero_add]

private theorem decode3Axes_reconstruct (da sa db sb dc sc j : Nat) :
    let d := decode3Axes da sa db sb dc sc j
    d.1 * sc + d.2.1 * sb + d.2.2.1 * sa + d.2.2.2 = j := by
  unfold decode3Axes; dsimp only
  rw [Nat.add_assoc, Nat.add_assoc, decodeAxis_reconstruct da sa _, decodeAxis_reconstruct db sb _, decodeAxis_reconstruct dc sc j]

private theorem coordOf_of_perm {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox da sa db sb dc sc va vb vc : Nat}
    (hOrd : dst.orderedAxes batchN outC h = (da, sa, db, sb, dc, sc))
    (hAx : neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hSum : ni * dst.nStride + oc * dst.cStride + y * dst.hStride = vc * sc + vb * sb + va * sa)
    (hUnpack : dst.axisOrder.unpack vc vb va = (ni, oc, y))
    (hva : va < da) (hvb : vb < db) (hvc : vc < dc) (hox : ox < outW) :
    dst.coordOf batchN outC h outW (dst.offset ni oc y ox) = some (ni, oc, y, ox) := by
  unfold NeViewDstPort.coordOf NeViewDstPort.offset
  have hAssoc : dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
      dst.base + (ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox) := by simp only [Nat.add_assoc]
  rw [hAssoc, ite_eq_right (fun hlt => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_right _ _))),
    Nat.add_sub_cancel_left, hOrd, hSum]; dsimp only
  rw [decode3Axes_encode hAx hva hvb hvc (Nat.lt_of_lt_of_le (mul2_lt_mul2 hox) (alignUp64_ge _))]; dsimp only
  simp only [hvc, hvb, hva, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2), hox, and_self, ↓reduceIte, hUnpack]

private theorem neViewDstPort_coordOf_offset_dma {dst : NeViewDstPort} {batchN outC h outW ni oc y ox : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW) :
    dst.offset ni oc y ox % 2 = 0 ∧ dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW ∧
    dst.coordOf batchN outC h outW (dst.offset ni oc y ox) = some (ni, oc, y, ox) := by
  have hOffEv : dst.offset ni oc y ox % 2 = 0 := by
    unfold NeViewDstPort.offset
    exact add_mod_eq_zero (add_mod_eq_zero (add_mod_eq_zero (add_mod_eq_zero (mod2_of_mod64 hBase)
      (mul_mod_eq_zero (mod2_of_mod64 hNSt))) (mul_mod_eq_zero (mod2_of_mod64 hCSt)))
      (mul_mod_eq_zero (mod2_of_mod64 hHSt))) (Nat.mul_mod_right 2 ox)
  have hOffLt : dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW := by
    unfold NeViewDstPort.offset NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]
    have hS : ni * dst.nStride + oc * dst.cStride + y * dst.hStride + (2 * ox + 1) <
        2 * outW + (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride := by
      have hC := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.nStride (Nat.le_sub_one_of_lt hni))
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.cStride (Nat.le_sub_one_of_lt hoc))
          (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.hStride (Nat.le_sub_one_of_lt hy)) (mul2_add1_lt hox)))
      rw [Nat.add_comm ((h - 1) * dst.hStride), Nat.add_comm ((outC - 1) * dst.cStride),
          Nat.add_comm ((batchN - 1) * dst.nStride)] at hC
      simpa only [Nat.add_assoc] using hC
    simpa only [Nat.add_assoc] using Nat.add_lt_add_left (Nat.lt_of_lt_of_le hS (alignUp64_ge _)) dst.base
  refine ⟨hOffEv, hOffLt, ?_⟩
  cases hOrd : dst.axisOrder
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd])
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx) rfl (by simp only [NeViewAxisOrder.unpack, hOrd]) hy hoc hni hox
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd])
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx) (Nat.add_right_comm _ _ _)
      (by simp only [NeViewAxisOrder.unpack, hOrd]) hoc hy hni hox
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd])
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx) (congrArg (· + _) (Nat.add_comm _ _))
      (by simp only [NeViewAxisOrder.unpack, hOrd]) hy hni hoc hox
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd]; rfl)
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx) (by rw [Nat.add_comm (ni * dst.nStride), Nat.add_right_comm])
      (by simp only [NeViewAxisOrder.unpack, hOrd]) hni hy hoc hox
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd]; rfl)
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx) (by rw [Nat.add_right_comm, Nat.add_comm (ni * dst.nStride)])
      (by simp only [NeViewAxisOrder.unpack, hOrd]) hoc hni hy hox
  · exact coordOf_of_perm (by simp only [NeViewDstPort.orderedAxes, hOrd]; rfl)
      (by simpa only [NeViewDstPort.orderedAxes, hOrd] using hAx)
      (by rw [Nat.add_comm (ni * dst.nStride), Nat.add_right_comm, Nat.add_comm (oc * dst.cStride)])
      (by simp only [NeViewAxisOrder.unpack, hOrd]) hni hoc hy hox

private theorem neViewDstPort_disjoint_outside_dma {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false) (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b) :
    dst.coordOf batchN outC h outW b = none ∧ dst.inWrittenRow batchN outC h outW b = false := by
  by_cases hlt : b < dst.base
  · simp [NeViewDstPort.coordOf, NeViewDstPort.inWrittenRow, hlt]
  · have hge : dst.base + dst.extent batchN outC h outW ≤ b := hDisj.resolve_left hlt
    have hExtEq : dst.extent batchN outC h outW =
        alignUp (2 * outW) 64 + ((h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride) := by
      unfold NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc (2 * outW), Nat.add_assoc (2 * outW)]
      exact alignUp64_add_mul64 _ _ (add_mod_eq_zero (add_mod_eq_zero (mul_mod_eq_zero hHSt) (mul_mod_eq_zero hCSt)) (mul_mod_eq_zero hNSt))
    have hImp : ∀ (da sa db sb dc sc : Nat),
        (da - 1) * sa + (db - 1) * sb + (dc - 1) * sc =
          (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride →
        let d := decode3Axes da sa db sb dc sc (b - dst.base)
        ¬(d.1 < dc ∧ d.2.1 < db ∧ d.2.2.1 < da ∧ d.2.2.2 < alignUp (2 * outW) 64) := by
      intro da sa db sb dc sc hSum d ⟨hvc, hvb, hva, hxb⟩
      have hA := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right sc (Nat.le_sub_one_of_lt hvc))
        (Nat.mul_le_mul_right sb (Nat.le_sub_one_of_lt hvb))) (Nat.mul_le_mul_right sa (Nat.le_sub_one_of_lt hva))
      rw [Nat.add_comm ((dc - 1) * sc + (db - 1) * sb), Nat.add_comm ((dc - 1) * sc), ← Nat.add_assoc] at hA
      have hLt : b - dst.base < dst.extent batchN outC h outW := by
        rw [← decode3Axes_reconstruct da sa db sb dc sc (b - dst.base), hExtEq, ← hSum, Nat.add_comm (alignUp (2 * outW) 64)]
        exact Nat.add_lt_add_of_le_of_lt hA hxb
      exact Nat.not_lt_of_ge (Nat.le_sub_of_add_le' hge) hLt
    have hSumOrd : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
        (da - 1) * sa + (db - 1) * sb + (dc - 1) * sc =
          (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride := by
      cases hOrd : dst.axisOrder <;> simp only [NeViewDstPort.orderedAxes, hOrd]
      · rw [Nat.add_comm ((outC - 1) * dst.cStride)]
      · rw [Nat.add_right_comm]
      · rw [Nat.add_comm ((batchN - 1) * dst.nStride), Nat.add_right_comm]
      · rw [Nat.add_right_comm, Nat.add_comm ((outC - 1) * dst.cStride)]
      · rw [Nat.add_comm ((batchN - 1) * dst.nStride), Nat.add_right_comm, Nat.add_comm ((outC - 1) * dst.cStride)]
    unfold NeViewDstPort.coordOf NeViewDstPort.inWrittenRow; simp only [hlt, hDma, Bool.false_eq_true, ↓reduceIte]
    generalize dst.orderedAxes batchN outC h = ax at hSumOrd ⊢; rcases ax with ⟨da, sa, db, sb, dc, sc⟩
    have hNo := hImp da sa db sb dc sc hSumOrd
    generalize decode3Axes da sa db sb dc sc (b - dst.base) = d at hNo ⊢; rcases d with ⟨vc, vb, va, xb⟩; dsimp only at hNo ⊢
    constructor
    · split
      · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5⟩
        exact absurd ⟨h1, h2, h3, Nat.lt_of_lt_of_le (by rw [← two_mul_div_two h4]; exact mul2_lt_mul2 h5) (alignUp64_ge _)⟩ hNo
      · rfl
    · cases hB : (decide (vc < dc) && decide (vb < db) && decide (va < da) && decide (xb < alignUp (2 * outW) 64)) with
      | false => rfl
      | true => simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact absurd ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩ hNo

private theorem read_writeNeViewDstRegion_same (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox : Nat} (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
      (dst.offset ni oc y ox / 2) none = val ni oc y ox := by
  rcases neViewDstPort_coordOf_offset_dma hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox with ⟨hEv, hLt, hCo⟩
  have hExtEv : (dst.base + dst.extent batchN outC h outW) % 2 = 0 :=
    add_mod_eq_zero (mod2_of_mod64 hBase) (mod2_of_mod64 (by unfold NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]; exact alignUp64_dvd _))
  have hIdxLt := Nat.lt_of_lt_of_le (div2_lt_of_lt_even hEv hExtEv (Nat.lt_of_succ_lt hLt)) (Nat.le_max_right buf.size _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, two_mul_div_two hEv, hCo]

private theorem read_writeNeViewDstRegion_disjoint (buf : Surface UInt16) {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false) (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hbEv : b % 2 = 0) (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none = buf.getD (b / 2) none := by
  rcases neViewDstPort_disjoint_outside_dma hDma hHSt hCSt hNSt hDisj with ⟨hCo, hRow⟩
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((dst.base + dst.extent batchN outC h outW) / 2)
  · simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, two_mul_div_two hbEv, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt hlt))]; rfl

private theorem canonChw_inWrittenRow_false_imp_disjoint {base : Nat} {d : TensorDims} {b : Nat}
    (hdPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hRowF : (MemPort.mk .chw base (surfPlane d) (surfRow d)).inWrittenRow
      d.c d.h d.w ((MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w) b = false) :
    b < base ∨ base + (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w ≤ b := by
  by_cases hlt : b < base; · exact Or.inl hlt
  · right; by_cases hGe : base + (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w ≤ b; · exact hGe
    · exfalso
      have hRowDvd : surfRow d % 64 = 0 := alignUp64_dvd _
      have hRowPos : 0 < surfRow d := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hdPos.2.2) (alignUp64_ge _)
      have hPlanePos : 0 < surfPlane d := Nat.mul_pos hdPos.2.1 hRowPos
      have hExtEq : (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w = d.c * surfPlane d := by
        unfold MemPort.extent; dsimp only
        have hM64 : ((d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) % 64 = 0 :=
          add_mod_eq_zero (mul_mod_eq_zero hRowDvd) (mul_mod_eq_zero (mul_mod_eq_zero (k := d.h) hRowDvd))
        rw [Nat.add_assoc (2 * d.w), alignUp64_add_mul64 _ _ hM64]
        change surfRow d + ((d.h - 1) * surfRow d + (d.c - 1) * (d.h * surfRow d)) = d.c * (d.h * surfRow d)
        rw [← Nat.add_assoc, nat_add_sub1_mul hdPos.2.1, nat_add_sub1_mul hdPos.1]
      have hjLt : b - base < d.c * surfPlane d := hExtEq ▸ Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hlt) (Nat.not_le.mp hGe)
      have hchLt : (b - base) / surfPlane d < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hyLt : (b - base) % surfPlane d / surfRow d < d.h :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (b - base) hPlanePos; unfold surfPlane at this; rwa [Nat.mul_comm])
      have hxbLt : (b - base) % surfPlane d % surfRow d < alignUp (2 * d.w) 64 := Nat.mod_lt _ hRowPos
      unfold MemPort.inWrittenRow at hRowF; simp only [hlt, hGe, hchLt, hyLt, hxbLt, decide_true, Bool.and_self] at hRowF; cases hRowF

private theorem writeNeViewBuf_step_canonChw
    {st : ProgState} {out0 : ValidatedSurface} {dst : NeViewDstPort} {batchN outC h outW : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2) (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hExtEq : dst.extent batchN outC h outW =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w)
    (outT : Tensor UInt16 outDims) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion := MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims))
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hr64, mul_mod_eq_zero hr64, alignUp64_ge _, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := fun buf ch r col => by
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hRange ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
    have hDisj : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
      change dst.base + _ ≤ _ ∨ _ ≤ dst.base at hRange; rw [← hExtEq] at hRange
      rcases hRange with h1 | h2
      · exact Or.inr (Nat.le_trans h1 hbLo)
      · exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h2)
    rw [read_writeNeViewDstRegion_disjoint buf hDma hHSt hCSt hNSt hbEv hDisj val]; exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht, hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [dstReg, ProgState.readBuf, ht, st'], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1
        have hy1' : y0 = y1 := by simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        have hDisj0 := canonChw_inWrittenRow_false_imp_disjoint hOutPos hRowF
        rw [← hExtEq] at hDisj0
        exact read_writeNeViewDstRegion_disjoint y0 hDma hHSt hCSt hNSt hbEv hDisj0 val⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ => exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha
        simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead
        subst hRead; dsimp only [regionDisjointFromWrite, dstReg] at hDisj; rw [ht, hlt] at hDisj
        have hTA : targetsAlias (.outputSurf out0.sect.addr sp) (.outputSurf out0.sect.addr sp2) = true := beq_self_eq_true _
        simp only [hTA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'], hReadLive y0 liveReg liveD liveT hLiveV hElem hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, by simp [st', hy0]⟩,
      ⟨sc', by simp [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0] at hy2
        have h1 : y0 = y1 := by simpa using hy1
        have h2 : y0 = y2 := by simpa using hy2
        rw [← h1, ← h2]⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 => exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | scratch sc2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      dsimp only [regionDisjointFromWrite, dstReg] at hDisj; rw [ht, hlt] at hDisj
      simp only [show targetsAlias (.scratch scSz) (.scratch sc2) = true from rfl,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'], hReadLive st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩

/-- Shared final assembly for DMA `.neView` tasks writing canonical CHW `outDims`. -/
private theorem neView_dma_step_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite} {st : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutNorm : TensorNormed outDims outT)
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hDstDma : dst.isL2 = false)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst
      (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w
      (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hExtEq : dst.extent batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w) =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < (if ctrl.transposeCW then w else c) ∧ y < h ∧
        ox < (if ctrl.transposeCW then c else w) ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) :
    let dstReg := MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims))
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dstReg outDims ∧ TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  dsimp only at hDmaProps
  rcases hDmaProps with ⟨hBase64, hH64, hC64, hN64, hNotL2, hNotIn, hAx⟩
  have hAx' := elim_bool_ite_pair (b := ctrl.transposeCW) (x := w) (y := c)
    (P := fun oc ow => let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN oc h
      neViewAxisOrderOk (alignUp (2 * ow) 64) da sa db sb dc sc = true) hAx
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_canonChw hOuts hOutPos hDstDma hBase64 hH64 hC64 hN64 hNotL2 hNotIn hOutMatch hAx' hExtEq outT
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) hMatch
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hAllRead hWb,
    hOuts', regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hNotL2), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

-- ============================================================================
-- 2. `validateDagReshape_sound`
-- ============================================================================

private theorem flat_lt_inDims {inDims outDims : TensorDims}
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
  have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ch.isLt)
  have hB : (ch.val * outDims.h + r.val) * outDims.w + col.val < outDims.c * outDims.h * outDims.w :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hA)
  rw [← Nat.mul_assoc, hCount]; exact hB

private theorem reshape_offset_match {base : Nat} {inDims outDims : TensorDims} {src : NeViewSrcPort}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w) (hBase : src.base = base)
    (hLayout :
      (outDims.w = inDims.w ∧ (outDims.h = 1 ∨ src.hStride = surfRow inDims) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      ((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w) ∧ (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)))
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    src.offset 0 ch.val r.val col.val =
      (MemPort.mk .chw base (surfPlane inDims) (surfRow inDims)).offset
        (flat / inHw) ((flat % inHw) / inDims.w) ((flat % inHw) % inDims.w) := by
  intro flat inHw
  have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
  have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
  rcases hLayout with ⟨hwEq, hhSt, hcSt⟩ | ⟨hDense, hhSt, hcSt⟩
  · have hFlatW : flat = (ch.val * outDims.h + r.val) * inDims.w + col.val := by simp [flat, hwEq]
    have hColLt : col.val < inDims.w := hwEq ▸ col.isLt
    rcases div_mod_linear (a := ch.val * outDims.h + r.val) hColLt with ⟨hDivW, hModW⟩
    rw [← hFlatW] at hDivW hModW
    have hInC : flat / inHw = (ch.val * outDims.h + r.val) / inDims.h := by
      rw [show inHw = inDims.w * inDims.h from Nat.mul_comm _ _, ← Nat.div_div_eq_div_mul, hDivW]
    have hInW : (flat % inHw) % inDims.w = col.val := by
      have h1 : flat % inDims.w = (inHw * (flat / inHw) + flat % inHw) % inDims.w := by rw [Nat.div_add_mod]
      rw [hModW, show inHw * (flat / inHw) = (inDims.h * (flat / inHw)) * inDims.w by
            dsimp only [inHw]; rw [Nat.mul_assoc, Nat.mul_comm inDims.w, ← Nat.mul_assoc],
          Nat.mul_add_mod_self_right] at h1
      exact h1.symm
    have hInH : (flat % inHw) / inDims.w = (ch.val * outDims.h + r.val) % inDims.h := by
      have h5 : (flat / inHw) * inDims.h + (flat % inHw) / inDims.w = ch.val * outDims.h + r.val := by
        apply Nat.eq_of_mul_eq_mul_right hInPos.2.2; apply Nat.add_right_cancel (m := col.val)
        calc ((flat / inHw) * inDims.h + (flat % inHw) / inDims.w) * inDims.w + col.val
            = (flat / inHw) * inHw + ((flat % inHw) / inDims.w * inDims.w + (flat % inHw) % inDims.w) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hInW]
          _ = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
              rw [Nat.mul_comm ((flat % inHw) / inDims.w), Nat.div_add_mod, Nat.mul_comm (flat / inHw), Nat.div_add_mod, hFlatW]
      rw [← h5, (div_mod_linear (a := flat / inHw) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos))).2]
    unfold NeViewSrcPort.offset MemPort.offset
    rw [hBase, coord_mul_eq_of_eq_one_or ch.isLt hcSt, coord_mul_eq_of_eq_one_or r.isLt hhSt, hInC, hInH, hInW]
    simp only [Nat.zero_mul, Nat.add_zero, surfPlane]
    have hRecomb : (ch.val * outDims.h + r.val) / inDims.h * inDims.h +
        (ch.val * outDims.h + r.val) % inDims.h = ch.val * outDims.h + r.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [Nat.add_assoc base, ← Nat.mul_assoc ch.val, ← Nat.add_mul,
      Nat.add_assoc base ((ch.val * outDims.h + r.val) / inDims.h * _),
      ← Nat.mul_assoc ((ch.val * outDims.h + r.val) / inDims.h), ← Nat.add_mul, hRecomb]
  · have hLhs : src.offset 0 ch.val r.val col.val = base + 2 * flat := by
      unfold NeViewSrcPort.offset
      rw [hBase, coord_mul_eq_of_eq_one_or ch.isLt hcSt, coord_mul_eq_of_eq_one_or r.isLt hhSt]
      simp only [Nat.zero_mul, Nat.add_zero, flat]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        show ch.val * (2 * outDims.h * outDims.w) = 2 * (ch.val * outDims.h * outDims.w) by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm, ← Nat.mul_assoc ch.val],
        Nat.mul_left_comm r.val 2, Nat.add_assoc base, Nat.add_assoc base]
    rw [hLhs]; unfold MemPort.offset
    rcases hDense with hw32 | ⟨hc1, hh1⟩
    · have hRowEq : surfRow inDims = 2 * inDims.w :=
        alignUp64_eq_self_of_dvd (by rw [show (64 : Nat) = 2 * 32 from rfl, Nat.mul_mod_mul_left, hw32, Nat.mul_zero])
      have hPlaneEq : surfPlane inDims = 2 * inHw := by unfold surfPlane; rw [hRowEq]; exact Nat.mul_left_comm inDims.h 2 inDims.w
      rw [hRowEq, hPlaneEq]; dsimp only
      have hFlatRecomb : (flat / inHw) * inHw + ((flat % inHw) / inDims.w) * inDims.w + (flat % inHw) % inDims.w = flat := by
        rw [Nat.add_assoc, Nat.mul_comm ((flat % inHw) / inDims.w), Nat.div_add_mod, Nat.mul_comm (flat / inHw), Nat.div_add_mod]
      rw [Nat.add_assoc base, Nat.add_assoc base, Nat.mul_left_comm (flat / inHw) 2,
        Nat.mul_left_comm ((flat % inHw) / inDims.w) 2, ← Nat.mul_add, ← Nat.mul_add, hFlatRecomb]
    · have hLtHw : flat < inHw := by rw [hc1, Nat.one_mul] at hFlatLt; exact hFlatLt
      have hLtW : flat < inDims.w := by simpa [inHw, hh1] using hLtHw
      rw [Nat.div_eq_of_lt hLtHw, Nat.mod_eq_of_lt hLtHw, Nat.div_eq_of_lt hLtW, Nat.mod_eq_of_lt hLtW]; simp

private theorem writeNeViewBuf_batch1_ignore_ni {st : ProgState} {dst : NeViewDstPort} {c h w : Nat}
    (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hCoord : ∀ b, dst.coordOf 1 c h w b = ((dst.toMemRegion3D c h w).port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2)) :
    st.writeNeViewBuf dst 1 c h w val = st.writeNeViewBuf dst 1 c h w (fun _ => val 0) := by
  have hReg : ∀ buf, writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) val =
      writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) (fun _ => val 0) := fun buf => by
    unfold writeNeViewDstRegion; congr 1; funext i; rw [hCoord (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf; cases dst.target <;> simp only [hReg]

private theorem neView_l2_stage_disjoint {target : Target} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {outDims : TensorDims} {th : Nat}
    {ctrl : NeViewCtrl} {srcStage? dstStage? : Option L2Range}
    (hDstTgt : (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = dst.target)
    (hDstExt : dst.extent 1 outDims.c outDims.h outDims.w = (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)
    (hDecDstSt : decodeNeViewDstStage target ws dst outDims.c outDims.w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst 1 outDims.c outDims.h outDims.w outDims.c outDims.w srcStage? dstStage?) = .ok ()) :
    (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = .l2 →
    ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint (L2Range.mk (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base
        ((dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base +
          (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)) = true := by
  intro hL23 r hr; have hL2 : dst.target = .l2 := hDstTgt ▸ hL23
  have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2; subst hDstNone
  simp only [Option.toList_none, List.append_nil] at hr
  cases hss : srcStage? with
  | none => simp [hss] at hr
  | some s =>
    simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
    have hBase3 : (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base = dst.base := by
      unfold NeViewDstPort.toMemRegion3D; split <;> rfl
    have hSplit : neViewL2Accesses src dst 1 outDims.c outDims.h outDims.w outDims.c outDims.w (some r) none =
        ((match src.target with
          | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent 1 outDims.c outDims.h outDims.w }, isWrite := false }]
          | _ => []) ++ [L2Access.mk r true]) ++
        [{ range := { lo := dst.base, hi := dst.base + dst.extent 1 outDims.c outDims.h outDims.w }, isWrite := true }] := by
      simp [neViewL2Accesses, hL2, List.append_assoc]; rfl
    rw [hss, hSplit] at hL2Ok; rw [hBase3, ← hDstExt]
    exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _)) (List.mem_singleton_self _) (Or.inl rfl)

theorem validateDagReshape_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hNormReq : applyNorm = false → TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagReshape info out0 ws inDims outDims srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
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
      let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      if applyNorm then neNorm v else v
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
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
  unfold validateDagReshape at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro ⟨batchN, c, h, w⟩ _ th ctrl _ _ hDims hDimsEq hTh hCtrl hNotT hSrc2 hVal
  apply except_bind_elim hVal; clear hVal; intro src hDecSrc hVal
  apply guardOk_elim hVal; clear hVal; intro _ hVal
  apply guardOk_3_elim hVal; clear hVal; intro hCanonEq hSrcTB _ hVal
  apply guardOk_elim hVal; clear hVal; intro hLayB hVal
  apply except_bind_elim hVal; clear hVal; intro dst hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hOrd hVal
  apply guardOk_elim hVal; clear hVal; intro hOutMatch hTail
  apply neView_tail_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; clear hDimsEq
  have hNotT' : ctrl.transposeCW = false := by simpa using guardOk_ok_dag hNotT
  clear hNotT
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq' hSrcTB
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩
  subst batchN c h w hDstRegEq hStagesEq
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq hSrcTB.1
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLayB
  have hLayProp :
      (outDims.w = inDims.w ∧ (outDims.h = 1 ∨ src.hStride = surfRow inDims) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      ((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w) ∧ (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)) := by
    rcases hLayB with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩; · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  rcases decodeNeViewDstPort_toMemRegion3D_props hOutPos hDecDst hOrd with ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩
  have hDstV : RegionValid (dst.toMemRegion3D outDims.c outDims.h outDims.w) outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT]; cases hAN : applyNorm with
    | true => simp only [↓reduceIte]; exact neNorm_neNorm _
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNormReq hAN _ _ _
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgt ▸ hReadSrc0
  have hSrcElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none).map neNorm = some (outT ch r col) := fun ch r col => by
    have hOff := reshape_offset_match hInPos hCount hSrcBase hLayProp ch r col; dsimp only at hOff
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val; let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
    have hEl := hSrcElem0 ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
      ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
    rw [hOff, hEl]; dsimp only [outT, flat, inHw, Option.map]
    cases hAN : applyNorm with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; exact hNormReq hAN _ _ _
  have hAllRead : ∀ ni < 1, ∀ ch < outDims.c, ∀ y < outDims.h, ∀ x < outDims.w,
      (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true := fun ni hni ch hch y hy x hx => by
    cases Nat.lt_one_iff.mp hni; have h := hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
    cases hg : srcBuf.getD (src.offset 0 ch y x / 2) none with | none => simp [hg] at h | some _ => rfl
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV (hDstTgt ▸ hNotIn) hOutMatch outT (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm) hSrcElem
  have hWb : st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    rw [writeNeViewBuf_batch1_ignore_ni _ hDstCoord, writeNeViewBuf_eq_writeBuf hDstTgt hDstExt hDstCoord hDstInRow]; exact hWb3
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hNotT']; exact hDecDst)
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hSrcDstDisj) hDecSrcSt hDecDstSt
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hL2Ok) hReadSrc hAllRead
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hWb),
    hOuts', regionMatches_poisonL2 hDstV hDstM (neView_l2_stage_disjoint hDstTgt hDstExt hDecDstSt hL2Ok), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

-- ============================================================================
-- 3. `validateDagTranspose_sound`
-- ============================================================================

private theorem elem_cons_false {a b : Nat} {xs : List Nat}
    (h : List.elem a (b :: xs) = false) : a ≠ b ∧ List.elem a xs = false := by
  unfold List.elem at h
  cases hab : (a == b) with
  | true => simp [hab] at h
  | false => simp only [hab] at h; exact ⟨beq_eq_false_iff_ne.mp hab, h⟩

private theorem listNodupB4_elim {a b c d : Nat} (h : listNodupB [a, b, c, d] = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases elem_cons_false h.1 with ⟨hab, h1⟩
  rcases elem_cons_false h1 with ⟨hac, h2⟩
  rcases elem_cons_false h2 with ⟨had, _⟩
  rcases elem_cons_false h.2.1 with ⟨hbc, h3⟩
  rcases elem_cons_false h3 with ⟨hbd, _⟩
  rcases elem_cons_false h.2.2.1 with ⟨hcd, _⟩
  exact ⟨hab, hac, had, hbc, hbd, hcd⟩

private theorem nat_lt4_ne0 {n : Nat} (hlt : n < 4) (hne : 0 ≠ n) : n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact absurd rfl hne
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact Or.inr (Or.inr rfl)
  | _ + 4 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem perm3_cases {b c d : Nat} (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hb0 : 0 ≠ b) (hc0 : 0 ≠ c) (hd0 : 0 ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #[0, b, c, d] = #[0, 1, 2, 3] ∨ #[0, b, c, d] = #[0, 1, 3, 2] ∨ #[0, b, c, d] = #[0, 2, 1, 3] ∨
    #[0, b, c, d] = #[0, 2, 3, 1] ∨ #[0, b, c, d] = #[0, 3, 1, 2] ∨ #[0, b, c, d] = #[0, 3, 2, 1] := by
  rcases nat_lt4_ne0 hb hb0 with rfl | rfl | rfl <;>
    rcases nat_lt4_ne0 hc hc0 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hbc
    | (rcases nat_lt4_ne0 hd hd0 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hbd | exact absurd rfl hcd
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private theorem validPerm4_size {perm : Array Nat} (hSz : perm.size = 4) (h0 : perm[0]! = 0) :
    ∃ b c d, perm = #[0, b, c, d] := by
  rcases perm with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> try cases hSz
  exact ⟨b, c, d, congrArg (fun x => #[x, b, c, d]) h0⟩

theorem validPerm4_cases {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  rcases validPerm4_size hSz h0 with ⟨b, c, d, rfl⟩
  unfold isValidPerm at hV
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hV
  have hsz4 : (#[0, b, c, d] : Array Nat).size = 4 := rfl
  rcases listNodupB4_elim hV.2 with ⟨hb0, hc0, hd0, hbc, hbd, hcd⟩
  exact perm3_cases (hV.1 1 (hsz4 ▸ by decide)) (hV.1 2 (hsz4 ▸ by decide)) (hV.1 3 (hsz4 ▸ by decide))
    hb0 hc0 hd0 hbc hbd hcd

private theorem transposeOut_eq {inDims outDims : TensorDims} {perm : Array Nat}
    {t : Tensor UInt16 inDims} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w} {ic iy ix : Nat}
    (hic : ic < inDims.c) (hiy : iy < inDims.h) (hix : ix < inDims.w)
    (h1 : transposeReadCoord perm ch.val r.val col.val 1 = ic)
    (h2 : transposeReadCoord perm ch.val r.val col.val 2 = iy)
    (h3 : transposeReadCoord perm ch.val r.val col.val 3 = ix) :
    (if hc : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
             transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
             transposeReadCoord perm ch.val r.val col.val 3 < inDims.w
     then t ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩ else 0x0000) = t ⟨ic, hic⟩ ⟨iy, hiy⟩ ⟨ix, hix⟩ := by
  subst h1 h2 h3; simp only [hic, hiy, hix, and_self, ↓reduceDIte]

private theorem dst_1ch_canonChw {dst : NeViewDstPort} {outDims : TensorDims} (hDma : dst.isL2 = false)
    (hCSt : outDims.c = 1 ∨ dst.cStride = surfPlane outDims) (hHSt : outDims.h = 1 ∨ dst.hStride = surfRow outDims) :
    dst.extent 1 outDims.c outDims.h outDims.w =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset 0 ch.val r.val col.val = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val := by
  refine ⟨?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or hCSt, mul_eq_of_eq_one_or hHSt]
  · unfold NeViewDstPort.offset MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [coord_mul_eq_of_eq_one_or ch.isLt hCSt, coord_mul_eq_of_eq_one_or r.isLt hHSt]

private theorem dst_nch_canonChw {dst : NeViewDstPort} {outDims : TensorDims} (hDma : dst.isL2 = false)
    (hNSt : outDims.c = 1 ∨ dst.nStride = surfPlane outDims) (hCSt : outDims.h = 1 ∨ dst.cStride = surfRow outDims) :
    dst.extent outDims.c outDims.h 1 outDims.w =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset ch.val r.val 0 col.val = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val := by
  refine ⟨?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or hNSt, mul_eq_of_eq_one_or hCSt]
  · unfold NeViewDstPort.offset MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [coord_mul_eq_of_eq_one_or ch.isLt hNSt, coord_mul_eq_of_eq_one_or r.isLt hCSt]

private theorem norm_some_eq {inDims : TensorDims} {t : Tensor UInt16 inDims}
    (hNorm : TensorNormed inDims t) {buf : Surface UInt16} {idx : Nat}
    {ic : Fin inDims.c} {iy : Fin inDims.h} {ix : Fin inDims.w} {v : UInt16}
    (hRead : buf.getD idx none = some (t ic iy ix)) (hv : v = t ic iy ix) :
    (buf.getD idx none).map neNorm = some v := by
  rw [hRead, hv]; exact congrArg some (hNorm ic iy ix)

private theorem transpose_plain_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w : Nat}
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hWPres : perm[3]! = 3 ∨ (inDims.w = 1 ∧ outDims.w = 1))
    (hDimsP : ((batchN = 1 ∧ c = outDims.c) ∧ h = outDims.h) ∧ w = outDims.w)
    (hSrcSt : (c = 1 ∨ src.cStride = dims4DStride inDims perm[1]!) ∧ (h = 1 ∨ src.hStride = dims4DStride inDims perm[2]!))
    (hDstSt : (c = 1 ∨ dst.cStride = surfPlane outDims) ∧ (h = 1 ∨ dst.hStride = surfRow outDims)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩ else 0x0000
    dst.extent batchN c h w = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < c ∧ y < h ∧ ox < w ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm = some (outT ch r col)) := by
  intro outT
  rcases hDimsP with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rcases dst_1ch_canonChw hDstDma hDstSt.1 hDstSt.2 with ⟨hExtEq, hDstOff⟩
  have hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.offset 0 ch.val r.val col.val = src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        outT ch r col = t ic iy ix := by
    intro ch r col
    unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [coord_mul_eq_of_eq_one_or ch.isLt hSrcSt.1, coord_mul_eq_of_eq_one_or r.isLt hSrcSt.2]
    clear hSrcSt hDstSt hExtEq hDstOff hCanonRead hNorm hDstDma
    rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
    · change outDims.c = inDims.c at hOutC; change outDims.h = inDims.h at hOutH; change outDims.w = inDims.w at hOutW
      exact ⟨⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩,
        rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩
    · change outDims.c = inDims.c at hOutC; change outDims.h = inDims.w at hOutH; change outDims.w = inDims.h at hOutW
      rcases hWPres.resolve_left (by decide) with ⟨hInW1, hOutW1⟩
      have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hOutW1 ▸ col.isLt)
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp ((hOutH.trans hInW1) ▸ r.isLt)
      exact ⟨⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩,
        by change src.base + ch.val * surfPlane inDims + r.val * 2 + 2 * col.val = _; rw [hcol0, hr0]; simp,
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · change outDims.c = inDims.h at hOutC; change outDims.h = inDims.c at hOutH; change outDims.w = inDims.w at hOutW
      exact ⟨⟨r.val, hOutH ▸ r.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩,
        by change src.base + ch.val * surfRow inDims + r.val * surfPlane inDims + 2 * col.val = _; rw [Nat.add_right_comm src.base],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · change outDims.c = inDims.h at hOutC; change outDims.h = inDims.w at hOutH; change outDims.w = inDims.c at hOutW
      rcases hWPres.resolve_left (by decide) with ⟨hInW1, hOutW1⟩
      have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hOutW1 ▸ col.isLt)
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp ((hOutH.trans hInW1) ▸ r.isLt)
      exact ⟨⟨col.val, hOutW ▸ col.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩,
        by change src.base + ch.val * surfRow inDims + r.val * 2 + 2 * col.val = _; rw [hcol0, hr0]; simp,
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · change outDims.c = inDims.w at hOutC; change outDims.h = inDims.c at hOutH; change outDims.w = inDims.h at hOutW
      rcases hWPres.resolve_left (by decide) with ⟨hInW1, hOutW1⟩
      have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hOutW1 ▸ col.isLt)
      have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ((hOutC.trans hInW1) ▸ ch.isLt)
      exact ⟨⟨r.val, hOutH ▸ r.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩,
        by change src.base + ch.val * 2 + r.val * surfPlane inDims + 2 * col.val = _; rw [hcol0, hch0]; simp,
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · change outDims.c = inDims.w at hOutC; change outDims.h = inDims.h at hOutH; change outDims.w = inDims.c at hOutW
      rcases hWPres.resolve_left (by decide) with ⟨hInW1, hOutW1⟩
      have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hOutW1 ▸ col.isLt)
      have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ((hOutC.trans hInW1) ▸ ch.isLt)
      exact ⟨⟨col.val, hOutW ▸ col.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩,
        by change src.base + ch.val * 2 + r.val * surfRow inDims + 2 * col.val = _; rw [hcol0, hch0]; simp,
        transposeOut_eq _ _ _ rfl rfl rfl⟩
  refine ⟨hExtEq, fun ni hni ch' hch' y hy x hx => ?_, fun ch r col => ?_⟩
  · cases Nat.lt_one_iff.mp hni
    obtain ⟨ic, iy, ix, hOff, _⟩ := hMap ⟨ch', hch'⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hOff, hCanonRead ic iy ix]; rfl
  · obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, ch.isLt, r.isLt, col.isLt,
      hDstOff ch r col, norm_some_eq hNorm (hOff ▸ hCanonRead ic iy ix) hOutEq⟩

private theorem tmode_pack {inDims outDims : TensorDims} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {outT : Tensor UInt16 outDims} {batchN c h w : Nat}
    (hNorm : TensorNormed inDims t)
    (hExtEq : dst.extent batchN w h c = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hAll : ∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w,
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.offset ni ch' y x = src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val)
    (hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        src.offset ni ox y oc = src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        outT ch r col = t ic iy ix) :
    dst.extent batchN w h c = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (outT ch r col)) :=
  ⟨hExtEq,
   fun ni hni ch' hch' y hy x hx => by obtain ⟨ic, iy, ix, hOff⟩ := hAll ni hni ch' hch' y hy x hx; rw [hOff, hCanonRead ic iy ix]; rfl,
   fun ch r col => by
     obtain ⟨ni, oc, y, ox, ic, iy, ix, hni, hoc, hy, hox, hD, hS, hO⟩ := hMap ch r col
     exact ⟨ni, oc, y, ox, hni, hoc, hy, hox, hD, norm_some_eq hNorm (hS ▸ hCanonRead ic iy ix) hO⟩⟩

private theorem tmode_nch_collapse_direct {inDims outDims : TensorDims} {perm : Array Nat}
    {d dC sN sC batchN c h w : Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    (hdPos : 0 < d) (hDimO : dimAt inDims (3 - perm[3]!) = d) (hDimC : dimAt inDims perm[3]! = dC)
    (hSN : dims4DStride inDims (3 - perm[3]!) = sN) (hSC : dims4DStride inDims perm[3]! = sC)
    (hPosO : (let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let ax := 3 - p3; if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0) = 1)
    (hPos3 : (let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      if p1 == 3 then 1 else if p2 == 3 then 2 else if p3 == 3 then 3 else 0) = 2)
    (hT :
      let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let aC := p3; let aOther := 3 - aC
      let posOf (ax : Nat) : Nat := if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
      let (aN, aH) := if dimAt inDims aOther > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w) = true ∧
      ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
       (c == 1 || src.cStride == dims4DStride inDims aC) &&
       (h == 1 || src.hStride == dims4DStride inDims aH)) = true ∧
      ((batchN == 1 || dst.nStride == dims4DStride outDims (posOf aN)) &&
       (w == 1 || dst.cStride == dims4DStride outDims (posOf 3)) &&
       (h == 1 || dst.hStride == dims4DStride outDims (posOf aH))) = true) :
    batchN = d ∧ c = dC ∧ h = 1 ∧ w = inDims.w ∧
    (d = 1 ∨ src.nStride = sN) ∧ (dC = 1 ∨ src.cStride = sC) ∧
    (d = 1 ∨ dst.nStride = surfPlane outDims) ∧ (inDims.w = 1 ∨ dst.cStride = surfRow outDims) := by
  dsimp only at hPosO hPos3 hT
  by_cases hgt : d > 1
  · have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) &&
        decide ((if (perm[1]! == 3 - perm[3]!) = true then 1
          else if (perm[2]! == 3 - perm[3]!) = true then 2
          else if (perm[3]! == 3 - perm[3]!) = true then 3 else 0) <
          (if (perm[1]! == 3) = true then 1 else if (perm[2]! == 3) = true then 2
          else if (perm[3]! == 3) = true then 3 else 0))) = true := by
      rw [hDimO, hPosO, hPos3]; simp only [hgt, decide_true, Bool.true_and]; rfl
    rw [hc] at hT; simp only [↓reduceIte] at hT; rcases hT with ⟨h1, h2, h3⟩
    rw [hDimO, hDimC] at h1; rw [hSN, hSC] at h2; rw [hPosO, hPos3] at h3
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2 h3
    change ((batchN = d ∧ c = dC) ∧ h = 1) ∧ w = inDims.w at h1
    rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, h2.1.1, h2.1.2, h3.1.1, h3.1.2⟩
  · have hd1 : d = 1 := Nat.le_antisymm (Nat.not_lt.mp hgt) hdPos
    have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) &&
        decide ((if (perm[1]! == 3 - perm[3]!) = true then 1
          else if (perm[2]! == 3 - perm[3]!) = true then 2
          else if (perm[3]! == 3 - perm[3]!) = true then 3 else 0) <
          (if (perm[1]! == 3) = true then 1 else if (perm[2]! == 3) = true then 2
          else if (perm[3]! == 3) = true then 3 else 0))) = false := by
      rw [hDimO]; simp only [hgt, decide_false, Bool.false_and]
    rw [hc] at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rcases hT with ⟨h1, h2, h3⟩
    rw [hDimO, hDimC] at h1; rw [hSC] at h2; rw [hPos3] at h3
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2 h3
    change ((batchN = 1 ∧ c = dC) ∧ h = d) ∧ w = inDims.w at h1
    rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hd1.symm, rfl, hd1, rfl, Or.inl hd1, h2.1.2, Or.inl hd1, h3.1.2⟩

private theorem tmode_1ch_collapse_direct {inDims outDims : TensorDims} {perm : Array Nat}
    {dC dH sC sH batchN c h w : Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    (hDimC : dimAt inDims perm[3]! = dC) (hDimH : dimAt inDims (3 - perm[3]!) = dH)
    (hSC : dims4DStride inDims perm[3]! = sC) (hSH : dims4DStride inDims (3 - perm[3]!) = sH)
    (hPosO : (let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let ax := 3 - p3; if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0) = 2)
    (hPos3 : (let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      if p1 == 3 then 1 else if p2 == 3 then 2 else if p3 == 3 then 3 else 0) = 1)
    (hT :
      let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let aC := p3; let aOther := 3 - aC
      let posOf (ax : Nat) : Nat := if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
      let (aN, aH) := if dimAt inDims aOther > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w) = true ∧
      ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
       (c == 1 || src.cStride == dims4DStride inDims aC) &&
       (h == 1 || src.hStride == dims4DStride inDims aH)) = true ∧
      ((batchN == 1 || dst.nStride == dims4DStride outDims (posOf aN)) &&
       (w == 1 || dst.cStride == dims4DStride outDims (posOf 3)) &&
       (h == 1 || dst.hStride == dims4DStride outDims (posOf aH))) = true) :
    batchN = 1 ∧ c = dC ∧ h = dH ∧ w = inDims.w ∧
    (dC = 1 ∨ src.cStride = sC) ∧ (dH = 1 ∨ src.hStride = sH) ∧
    (inDims.w = 1 ∨ dst.cStride = surfPlane outDims) ∧ (dH = 1 ∨ dst.hStride = surfRow outDims) := by
  dsimp only at hPosO hPos3 hT
  have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) &&
      decide ((if (perm[1]! == 3 - perm[3]!) = true then 1
        else if (perm[2]! == 3 - perm[3]!) = true then 2
        else if (perm[3]! == 3 - perm[3]!) = true then 3 else 0) <
        (if (perm[1]! == 3) = true then 1 else if (perm[2]! == 3) = true then 2
        else if (perm[3]! == 3) = true then 3 else 0))) = false := by
    rw [hPosO, hPos3]; exact Bool.and_false _
  rw [hc] at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rcases hT with ⟨h1, h2, h3⟩
  rw [hDimC, hDimH] at h1; rw [hSC, hSH] at h2; rw [hPosO, hPos3] at h3
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2 h3
  change ((batchN = 1 ∧ c = dC) ∧ h = dH) ∧ w = inDims.w at h1
  rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, h2.1.2, h2.2, h3.1.2, h3.2⟩

private theorem transpose_tmode_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w : Nat}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hTGuard : perm[3]! ≠ 3)
    (hTChecks :
      let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let aC := p3; let aOther := 3 - aC
      let posOf (ax : Nat) : Nat := if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
      let (aN, aH) := if dimAt inDims aOther > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w) = true ∧
      ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
       (c == 1 || src.cStride == dims4DStride inDims aC) &&
       (h == 1 || src.hStride == dims4DStride inDims aH)) = true ∧
      ((batchN == 1 || dst.nStride == dims4DStride outDims (posOf aN)) &&
       (w == 1 || dst.cStride == dims4DStride outDims (posOf 3)) &&
       (h == 1 || dst.hStride == dims4DStride outDims (posOf aH))) = true) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩ else 0x0000
    dst.extent batchN w h c = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (outT ch r col)) := by
  intro outT
  rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hTGuard
  · change outDims.c = inDims.c at hOutC; change outDims.h = inDims.w at hOutH; change outDims.w = inDims.h at hOutW
    have hRes := tmode_nch_collapse_direct (d := inDims.c) (dC := inDims.h) (sN := surfPlane inDims) (sC := surfRow inDims)
      hInPos.1 rfl rfl rfl rfl rfl rfl hTChecks
    clear hTChecks hTGuard; rcases hRes with ⟨rfl, rfl, rfl, rfl, hSN, hSC, hDN, hDC⟩
    rcases dst_nch_canonChw hDstDma (hOutC.symm ▸ hDN) (hOutH.symm ▸ hDC) with ⟨hExtEq, hDstOff⟩
    have hOff : ∀ ic iy ix, ic < inDims.c → iy < inDims.h →
        src.offset ic iy 0 ix = src.base + ic * surfPlane inDims + iy * surfRow inDims + 2 * ix := by
      intro ic iy ix hic hiy; unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
      rw [coord_mul_eq_of_eq_one_or hic hSN, coord_mul_eq_of_eq_one_or hiy hSC]
    exact tmode_pack hNorm (by rw [← hOutC, ← hOutH, ← hOutW]; exact hExtEq) hCanonRead
      (fun ni hni ch' hch' y hy x hx => by cases Nat.lt_one_iff.mp hy; exact ⟨⟨ni, hni⟩, ⟨ch', hch'⟩, ⟨x, hx⟩, hOff _ _ _ hni hch'⟩)
      (fun ch r col => ⟨ch.val, r.val, 0, col.val, ⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩,
        hOutC ▸ ch.isLt, hOutH ▸ r.isLt, Nat.zero_lt_one, hOutW ▸ col.isLt, hDstOff ch r col,
        hOff _ _ _ (hOutC ▸ ch.isLt) (hOutW ▸ col.isLt), transposeOut_eq _ _ _ rfl rfl rfl⟩)
  · exact absurd rfl hTGuard
  · change outDims.c = inDims.h at hOutC; change outDims.h = inDims.w at hOutH; change outDims.w = inDims.c at hOutW
    have hRes := tmode_nch_collapse_direct (d := inDims.h) (dC := inDims.c) (sN := surfRow inDims) (sC := surfPlane inDims)
      hInPos.2.1 rfl rfl rfl rfl rfl rfl hTChecks
    clear hTChecks hTGuard; rcases hRes with ⟨rfl, rfl, rfl, rfl, hSN, hSC, hDN, hDC⟩
    rcases dst_nch_canonChw hDstDma (hOutC.symm ▸ hDN) (hOutH.symm ▸ hDC) with ⟨hExtEq, hDstOff⟩
    have hOff : ∀ ic iy ix, ic < inDims.c → iy < inDims.h →
        src.offset iy ic 0 ix = src.base + ic * surfPlane inDims + iy * surfRow inDims + 2 * ix := by
      intro ic iy ix hic hiy; unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
      rw [coord_mul_eq_of_eq_one_or hiy hSN, coord_mul_eq_of_eq_one_or hic hSC, Nat.add_right_comm src.base]
    exact tmode_pack hNorm (by rw [← hOutC, ← hOutH, ← hOutW]; exact hExtEq) hCanonRead
      (fun ni hni ch' hch' y hy x hx => by cases Nat.lt_one_iff.mp hy; exact ⟨⟨ch', hch'⟩, ⟨ni, hni⟩, ⟨x, hx⟩, hOff _ _ _ hch' hni⟩)
      (fun ch r col => ⟨ch.val, r.val, 0, col.val, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩,
        hOutC ▸ ch.isLt, hOutH ▸ r.isLt, Nat.zero_lt_one, hOutW ▸ col.isLt, hDstOff ch r col,
        hOff _ _ _ (hOutW ▸ col.isLt) (hOutC ▸ ch.isLt), transposeOut_eq _ _ _ rfl rfl rfl⟩)
  · change outDims.c = inDims.w at hOutC; change outDims.h = inDims.c at hOutH; change outDims.w = inDims.h at hOutW
    have hRes := tmode_1ch_collapse_direct (dC := inDims.h) (dH := inDims.c) (sC := surfRow inDims) (sH := surfPlane inDims)
      rfl rfl rfl rfl rfl rfl hTChecks
    clear hTChecks hTGuard; rcases hRes with ⟨rfl, rfl, rfl, rfl, hSC, hSH, hDC, hDH⟩
    rcases dst_1ch_canonChw hDstDma (hOutC.symm ▸ hDC) (hOutH.symm ▸ hDH) with ⟨hExtEq, hDstOff⟩
    have hOff : ∀ ic iy ix, ic < inDims.c → iy < inDims.h →
        src.offset 0 iy ic ix = src.base + ic * surfPlane inDims + iy * surfRow inDims + 2 * ix := by
      intro ic iy ix hic hiy; unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
      rw [coord_mul_eq_of_eq_one_or hiy hSC, coord_mul_eq_of_eq_one_or hic hSH, Nat.add_right_comm src.base]
    exact tmode_pack hNorm (by rw [← hOutC, ← hOutH, ← hOutW]; exact hExtEq) hCanonRead
      (fun ni hni ch' hch' y hy x hx => by cases Nat.lt_one_iff.mp hni; exact ⟨⟨y, hy⟩, ⟨ch', hch'⟩, ⟨x, hx⟩, hOff _ _ _ hy hch'⟩)
      (fun ch r col => ⟨0, ch.val, r.val, col.val, ⟨r.val, hOutH ▸ r.isLt⟩, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩,
        Nat.zero_lt_one, hOutC ▸ ch.isLt, hOutH ▸ r.isLt, hOutW ▸ col.isLt, hDstOff ch r col,
        hOff _ _ _ (hOutH ▸ r.isLt) (hOutW ▸ col.isLt), transposeOut_eq _ _ _ rfl rfl rfl⟩)
  · change outDims.c = inDims.w at hOutC; change outDims.h = inDims.h at hOutH; change outDims.w = inDims.c at hOutW
    have hRes := tmode_1ch_collapse_direct (dC := inDims.c) (dH := inDims.h) (sC := surfPlane inDims) (sH := surfRow inDims)
      rfl rfl rfl rfl rfl rfl hTChecks
    clear hTChecks hTGuard; rcases hRes with ⟨rfl, rfl, rfl, rfl, hSC, hSH, hDC, hDH⟩
    rcases dst_1ch_canonChw hDstDma (hOutC.symm ▸ hDC) (hOutH.symm ▸ hDH) with ⟨hExtEq, hDstOff⟩
    have hOff : ∀ ic iy ix, ic < inDims.c → iy < inDims.h →
        src.offset 0 ic iy ix = src.base + ic * surfPlane inDims + iy * surfRow inDims + 2 * ix := by
      intro ic iy ix hic hiy; unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
      rw [coord_mul_eq_of_eq_one_or hic hSC, coord_mul_eq_of_eq_one_or hiy hSH]
    exact tmode_pack hNorm (by rw [← hOutC, ← hOutH, ← hOutW]; exact hExtEq) hCanonRead
      (fun ni hni ch' hch' y hy x hx => by cases Nat.lt_one_iff.mp hni; exact ⟨⟨ch', hch'⟩, ⟨y, hy⟩, ⟨x, hx⟩, hOff _ _ _ hch' hy⟩)
      (fun ch r col => ⟨0, ch.val, r.val, col.val, ⟨col.val, hOutW ▸ col.isLt⟩, ⟨r.val, hOutH ▸ r.isLt⟩, ⟨ch.val, hOutC ▸ ch.isLt⟩,
        Nat.zero_lt_one, hOutC ▸ ch.isLt, hOutH ▸ r.isLt, hOutW ▸ col.isLt, hDstOff ch r col,
        hOff _ _ _ (hOutW ▸ col.isLt) (hOutH ▸ r.isLt), transposeOut_eq _ _ _ rfl rfl rfl⟩)

theorem validateDagTranspose_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {perm : Array Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hNorm : TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagTranspose info out0 ws inDims outDims perm srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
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
  unfold validateDagTranspose at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply guardOk_elim hVal; clear hVal; intro hPermOk hVal
  apply guardOk_elim hVal; clear hVal; intro hOutD hVal
  apply except_bind_6_elim hVal; clear hVal; intro ⟨batchN, c, h, w⟩ th ctrl _ src dst hDims hTh hCtrl hSrc2 hDecSrc hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hDmaB hVal
  apply guardOk_3_elim hVal; clear hVal; intro hCanonEq hSrcTB hOutMatch hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hPermOk hOutD hSrcTB
  rcases hPermOk with ⟨⟨hPermSz, hPerm0⟩, hPermV⟩
  rcases hOutD with ⟨⟨hOutC, hOutH⟩, hOutW⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq hSrcTB.1
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgt ▸ hReadSrc0
  have hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none =
        some (t ic iy ix) := fun ic iy ix => hSrcBase ▸ hSrcElem0 ic iy ix
  have hOutNorm : TensorNormed outDims outT := by
    intro ch r col; dsimp only [outT]; split
    · exact hNorm _ _ _
    · rfl
  have hPermCases := validPerm4_cases hPermSz hPerm0 hPermV
  clear hDmaB hCanonEq hSrcTB hSrcTgt hSrcBase hReadSrc0 hSrcElem0 hPermSz hPerm0 hPermV
  apply ite_branch_elim hVal
  · clear hVal; intro hNotT hPlain
    have hT : ctrl.transposeCW = false := by simpa using hNotT
    apply guardOk_4_elim hPlain; clear hPlain; intro hWPres hDimsP hSrcSt hDstSt hTail
    apply neView_tail_ite_elim hTail; clear hTail
    intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
    subst hDstRegEq hStagesEq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hWPres hDimsP hSrcSt hDstSt
    rcases transpose_plain_branch hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead
        hWPres hDimsP hSrcSt hDstSt with ⟨hExtEq, hAllRead, hMatch⟩
    exact neView_dma_step_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc
      hDecDst hDstDma hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hExtEq) hAllRead
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hMatch)
  · clear hVal; intro hNotT hTMode
    have hT : ctrl.transposeCW = true := by cases htc : ctrl.transposeCW <;> simp [htc] at hNotT ⊢
    apply guardOk_elim hTMode; clear hTMode; intro hTGuard hTMode
    apply guardOk_3_elim hTMode; clear hTMode; intro hDimsT hSrcSt hDstSt hTail
    apply neView_tail_ite_elim hTail; clear hTail
    intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
    subst hDstRegEq hStagesEq
    have hDstSt' := elim_bool_ite_pair_true (P := fun oc _ =>
      let p1 := perm[1]!; let p2 := perm[2]!; let p3 := perm[3]!
      let aC := p3; let aOther := 3 - aC
      let posOf (ax : Nat) : Nat := if p1 == ax then 1 else if p2 == ax then 2 else if p3 == ax then 3 else 0
      let (aN, aH) := if dimAt inDims aOther > 1 && posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      ((batchN == 1 || dst.nStride == dims4DStride outDims (posOf aN)) &&
       (oc == 1 || dst.cStride == dims4DStride outDims (posOf 3)) &&
       (h == 1 || dst.hStride == dims4DStride outDims (posOf aH))) = true) hT hDstSt
    simp only [Bool.and_eq_true, bne_iff_ne] at hTGuard
    rcases transpose_tmode_branch hInPos hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead
        hTGuard.1 ⟨hDimsT, hSrcSt, hDstSt'⟩ with ⟨hExtEq, hAllRead, hMatch⟩
    exact neView_dma_step_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc
      hDecDst hDstDma hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc
      (by simp only [hT, ↓reduceIte]; exact hExtEq) hAllRead
      (by simp only [hT, ↓reduceIte]; exact hMatch)

-- ============================================================================
-- 4. `validateDagMatmulTr_sound`
-- ============================================================================

private theorem mul_sub1_add_sub1 {a b : Nat} (ha : 0 < a) (hb : 0 < b) : b - 1 + (a - 1) * b = a * b - 1 := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ b' =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul]
      rw [Nat.add_comm b' (a' * (b' + 1)), ← Nat.add_assoc, Nat.add_sub_cancel]

theorem validateDagMatmulTr_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {heads rows cols : Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 { c := heads * rows, h := 1, w := cols }}
    (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg { c := heads * rows, h := 1, w := cols } t)
    (hVal : validateDagMatmulTr info out0 ws heads rows cols srcReg taskId = .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
    let outT : Tensor UInt16 outDims := fun outCh _ outW =>
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      neNorm (t ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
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
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨Nat.mul_pos hPos.1 hPos.2.2, Nat.zero_lt_one, hPos.2.1⟩
  unfold validateDagMatmulTr at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro ⟨batchN, c, h, w⟩ _ th ctrl _ _ hDims hDimsEq hTh hCtrl hTMode hSrc2 hVal
  apply except_bind_2_elim hVal; clear hVal; intro src dst hDecSrc hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hDmaB hVal
  apply guardOk_5_elim hVal; clear hVal; intro hCanonEq hSrcTB hSrcSt hDstSt hOutMatch hTail
  apply neView_tail_ite_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; clear hDimsEq
  have hTMode' := guardOk_ok_dag hTMode; clear hTMode
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq' hSrcTB
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩; subst batchN c h w hDstRegEq hStagesEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTMode' hSrcSt hDstSt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB; have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq hSrcTB.1
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  have hOutCVal : (if ctrl.transposeCW = true then cols else rows) = cols := by
    rcases hTMode' with hT | ⟨rfl, rfl⟩; · simp [hT]
    · split <;> rfl
  have hOutWVal : (if ctrl.transposeCW = true then rows else cols) = rows := by
    rcases hTMode' with hT | ⟨rfl, rfl⟩; · simp [hT]
    · split <;> rfl
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgt ▸ hReadSrc0
  have hOutPlane : surfPlane outDims = surfRow outDims := Nat.one_mul _
  clear hDmaB hCanonEq hSrcTB hSrcTgt hReadSrc0
  have hSrcRead : ∀ (ni : Fin heads) (ri : Fin rows) (ci : Fin cols),
      srcBuf.getD (src.offset ni.val ri.val 0 ci.val / 2) none =
        some (t ⟨ni.val * rows + ri.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ri.isLt _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right rows ni.isLt)⟩ ⟨0, Nat.zero_lt_one⟩ ci) := fun ni ri ci => by
    have hOff : src.offset ni.val ri.val 0 ci.val =
        (MemPort.mk .chw srcReg.port.base (surfRow { c := heads * rows, h := 1, w := cols })
          (surfRow { c := heads * rows, h := 1, w := cols })).offset (ni.val * rows + ri.val) 0 ci.val := by
      unfold NeViewSrcPort.offset MemPort.offset
      rw [hSrcBase, coord_mul_eq_of_eq_one_or ni.isLt hSrcSt.2, coord_mul_eq_of_eq_one_or ri.isLt hSrcSt.1]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hOff]; exact hSrcElem0 ⟨ni.val * rows + ri.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ci
  have hAllRead : ∀ ni < heads, ∀ ch < rows, ∀ y < 1, ∀ x < cols, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true :=
    fun ni hni ch hch y hy x hx => by cases Nat.lt_one_iff.mp hy; rw [hSrcRead ⟨ni, hni⟩ ⟨ch, hch⟩ ⟨x, hx⟩]; rfl
  have hExtEq : dst.extent heads (if ctrl.transposeCW = true then cols else rows) 1 (if ctrl.transposeCW = true then rows else cols) =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w := by
    rw [hOutCVal, hOutWVal]; unfold NeViewDstPort.extent MemPort.extent
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, hOutPlane, outDims]
    rw [mul_eq_of_eq_one_or hDstSt.1, mul_eq_of_eq_one_or hDstSt.2,
      Nat.add_assoc (2 * rows), ← Nat.mul_assoc (heads - 1), ← Nat.add_mul, mul_sub1_add_sub1 hPos.1 hPos.2.2]
  have hMatchProp : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < heads ∧ oc < (if ctrl.transposeCW = true then cols else rows) ∧
        y < 1 ∧ ox < (if ctrl.transposeCW = true then rows else cols) ∧
        dst.offset ni oc y ox = (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col)) := fun ch r col => by
    let bi := ch.val / cols; let ci := ch.val % cols
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hci : ci < cols := Nat.mod_lt _ hPos.2.2
    refine ⟨bi, ci, 0, col.val, hbi, hOutCVal.symm ▸ hci, Nat.zero_lt_one, hOutWVal.symm ▸ col.isLt, ?_, ?_⟩
    · unfold NeViewDstPort.offset MemPort.offset
      simp only [Nat.lt_one_iff.mp r.isLt, Nat.zero_mul, Nat.add_zero, hOutPlane]
      rw [coord_mul_eq_of_eq_one_or hbi hDstSt.2, coord_mul_eq_of_eq_one_or hci hDstSt.1,
        ← show bi * cols + ci = ch.val by simp only [bi, ci]; rw [Nat.mul_comm, Nat.div_add_mod],
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc dst.base]
    · dsimp only [outT]; rcases hTMode' with hT | ⟨hR1, hC1⟩
      · simp only [hT, ↓reduceIte]; rw [hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
      · have hci0 : ci = 0 := Nat.lt_one_iff.mp (hC1 ▸ hci)
        have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hR1 ▸ col.isLt)
        have hSwapEq : (if ctrl.transposeCW = true then (col.val, ci) else (ci, col.val)) = (col.val, ci) := by
          split <;> simp [hci0, hcol0]
        rw [hSwapEq, hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
  rw [show MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)) =
      MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)) by rw [hOutPlane]]
  exact neView_dma_step_sound hOuts hOutPos (fun _ _ _ => neNorm_neNorm _) hKnown hDims hTh hCtrl
    hSrc2 hDecSrc hDecDst hDstDma hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hExtEq hAllRead hMatchProp

end Vane.Proofs
