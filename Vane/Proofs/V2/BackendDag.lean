import Vane.Spec.FrozenBackendDag
import Vane.Backend.ValidateDag
import Vane.Backend.SyncAndEmit
import Vane.Proofs.V2.BackendPe
import Vane.Proofs.V2.BackendNeAct

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act DAG compilation

Proves `Vane.Proofs.V2.backend_dag_sound : Vane.Spec.S_c2_dag` (and `Vane.Proofs.V2.s_c2_dag_unfolded`)
by composing:
1. `MemPort` geometry, `coordOf_offset`, `coordOf_disjoint`, and `writeRegion` read-after-write /
   frame lemmas for both `.chw` (surfaces & BAR 3 scratch) and `.hcw` (L2 SRAM).
2. Single-step invariant preservation `validateDagStep_sound` over `LiveStateMatch`, reusing
   `pwlLut_eval_eq_op` from `Vane.Proofs.V2.BackendNeAct`.
3. Structural list induction `validateDagSteps_sound` → `validateDagHwx_sound` →
   `compileAneProgram_dag_validated` → `backend_dag_sound`.
-/

namespace Vane.Proofs.V2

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
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. `MemPort` Geometry & `writeRegion` Frame / Read-After-Write Lemmas
-- ============================================================================

theorem alignUp64_ge (n : Nat) : n ≤ alignUp n 64 := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem alignUp64_dvd (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact beq_iff_eq.mp h
  · next h =>
    have hne : n % 64 ≠ 0 := by simpa using h
    have hlt : n % 64 < 64 := Nat.mod_lt _ (by omega)
    omega

theorem alignUp64_le_of_le_dvd {a b : Nat} (hle : a ≤ b) (hdvd : b % 64 = 0) :
    alignUp a 64 ≤ b := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · exact hle
  · rename_i hne
    have hne' : a % 64 ≠ 0 := by simpa using hne
    have hlt : a % 64 < 64 := Nat.mod_lt a (by omega)
    omega

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
def memPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

private theorem checkStrides_elim {p : MemPort} {c h w : Nat} {name : String}
    (hOk : p.checkStrides c h w name = .ok ()) : memPortStridesOk p c h w := by
  unfold MemPort.checkStrides at hOk; unfold memPortStridesOk
  cases hl : p.layout <;> simp only [hl] at hOk ⊢ <;>
  · split at hOk
    · cases hOk
    · rename_i hAlign
      split at hOk
      · cases hOk
      · rename_i hStride
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hAlign hStride
        exact ⟨by omega, by omega, by omega, hStride.1, hStride.2⟩

private theorem memPort_offset_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 := by
  unfold MemPort.offset memPortStridesOk at *
  cases hl : p.layout <;> rw [hl] at hs
  · rcases hs with ⟨hb, hr, hc, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega
  · rcases hs with ⟨hb, hc, hr, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega

private theorem memPort_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 := by
  have he : p.extent c h w % 64 = 0 := by unfold MemPort.extent; cases p.layout <;> exact alignUp64_dvd _
  have hb : p.base % 64 = 0 := by
    unfold memPortStridesOk at hs; cases hl : p.layout <;> rw [hl] at hs <;> exact hs.1
  omega

private theorem memPort_offset_bounds {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w := by
  unfold MemPort.offset MemPort.extent memPortStridesOk at *
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have hge := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
    have h1 : ch * p.chanStride ≤ (c - 1) * p.chanStride := Nat.mul_le_mul_right _ (by omega)
    have h2 : y * p.rowStride ≤ (h - 1) * p.rowStride := Nat.mul_le_mul_right _ (by omega)
    omega
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hge := alignUp64_ge (h * p.rowStride)
    have h1 : ch * p.chanStride + 2 * x + 1 < (ch + 1) * p.chanStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (ch + 1) * p.chanStride ≤ c * p.chanStride := Nat.mul_le_mul_right _ hch
    have h3 : y * p.rowStride + ch * p.chanStride + 2 * x + 1 < (y + 1) * p.rowStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (y + 1) * p.rowStride ≤ h * p.rowStride := Nat.mul_le_mul_right _ hy
    omega

theorem div_mod_linear {a b s : Nat} (hb : b < s) :
    (a * s + b) / s = a ∧ (a * s + b) % s = b := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have heq : a * s + b = b + s * a := by rw [Nat.mul_comm s a]; omega
  exact ⟨by rw [heq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hb, Nat.zero_add],
         by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩

private theorem memPort_coordOf_offset {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.coordOf c h w (p.offset ch y x) = some (ch, y, x) := by
  unfold MemPort.coordOf MemPort.offset memPortStridesOk at *
  have hgeB : ¬(p.base + ch * p.chanStride + y * p.rowStride + 2 * x < p.base) := by omega
  have hsub : p.base + ch * p.chanStride + y * p.rowStride + 2 * x - p.base =
      ch * p.chanStride + y * p.rowStride + 2 * x := by omega
  simp only [hgeB, ↓reduceIte, hsub]
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have hrcLt : y * p.rowStride + 2 * x < p.chanStride := by
      have h1 : y * p.rowStride + 2 * x < (y + 1) * p.rowStride := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hy) hchan)
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) hrcLt
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) (show 2 * x < p.rowStride by omega)
    have hAssoc : ch * p.chanStride + y * p.rowStride + 2 * x =
        ch * p.chanStride + (y * p.rowStride + 2 * x) := by omega
    rw [hAssoc, hdC, hmC, hdR, hmR]
    simp only [hch, hy, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, hx, and_self, ↓reduceIte]
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hcxLt : ch * p.chanStride + 2 * x < p.rowStride := by
      have h1 : ch * p.chanStride + 2 * x < (ch + 1) * p.chanStride := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hch) hrow)
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) hcxLt
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) (show 2 * x < p.chanStride by omega)
    have hAssoc : ch * p.chanStride + y * p.rowStride + 2 * x =
        y * p.rowStride + (ch * p.chanStride + 2 * x) := by omega
    rw [hAssoc, hdR, hmR, hdC, hmC]
    simp only [hch, hy, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, hx, and_self, ↓reduceIte]

private theorem memPort_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold MemPort.extent memPortStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · rcases hs with ⟨_, _, _, hrow, hchan⟩
      have hgeExt := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
      split
      · rename_i hcond; rcases hcond with ⟨hch, hy, _, hx⟩
        have h1 := Nat.div_add_mod (b - p.base) p.chanStride
        have h2 := Nat.div_add_mod ((b - p.base) % p.chanStride) p.rowStride
        rw [Nat.mul_comm p.chanStride] at h1
        rw [Nat.mul_comm p.rowStride] at h2
        have h3 : (b - p.base) / p.chanStride * p.chanStride ≤ (c - 1) * p.chanStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : (b - p.base) % p.chanStride / p.rowStride * p.rowStride ≤ (h - 1) * p.rowStride :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rfl
    · rcases hs with ⟨_, _, _, hchan, hrow⟩
      have hgeExt := alignUp64_ge (h * p.rowStride)
      have hrowPos : 0 < p.rowStride := Nat.lt_of_lt_of_le (Nat.mul_pos hc0 (by omega)) hrow
      split
      · rename_i hcond; rcases hcond with ⟨_, hy, _, _⟩
        have h1 := Nat.div_add_mod (b - p.base) p.rowStride
        rw [Nat.mul_comm p.rowStride] at h1
        have hmod : (b - p.base) % p.rowStride < p.rowStride := Nat.mod_lt _ hrowPos
        have h2 : ((b - p.base) / p.rowStride + 1) * p.rowStride ≤ h * p.rowStride :=
          Nat.mul_le_mul_right _ hy
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      · rfl

private theorem read_writeRegion_same (buf : Surface UInt16) {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (p.offset ch y x / 2) none = val ch y x := by
  have hev := memPort_offset_even hs ch y x
  have hbe := memPort_base_ext_even hs
  have ⟨_, hlt⟩ := memPort_offset_bounds hs hch hy hx
  have hIdxLt : p.offset ch y x / 2 < max buf.size ((p.base + p.extent c h w) / 2) := by omega
  have hMul : 2 * (p.offset ch y x / 2) = p.offset ch y x := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul,
    memPort_coordOf_offset hs hch hy hx]

theorem memPort_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) :
    p.inWrittenRow c h w ext b = false := by
  unfold MemPort.inWrittenRow
  cases p.layout <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
  · split
    · rfl
    · rename_i h; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem read_writeRegion_outside_cell (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0)
    (hCoord : p.coordOf c h w b = none)
    (hRow : p.inWrittenRow c h w ext b = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  have hMul : 2 * (b / 2) = b := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((p.base + ext) / 2)
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hMul,
      hCoord, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem read_writeRegion_disjoint (buf : Surface UInt16) {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (b / 2) none = buf.getD (b / 2) none :=
  read_writeRegion_outside_cell buf hbEv (memPort_coordOf_disjoint hs hc0 hh0 hw0 hDisj)
    (memPort_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) b hDisj) val

private theorem read_poisonRange_disjoint (buf : Surface UInt16) {p : MemPort} {c h w lo hi : Nat}
    (hs : memPortStridesOk p c h w)
    (hDisj : hi ≤ p.base ∨ p.base + p.extent c h w ≤ lo)
    (ch : Fin c) (r : Fin h) (col : Fin w) :
    (poisonRange buf lo hi).getD (p.offset ch.val r.val col.val / 2) none =
      buf.getD (p.offset ch.val r.val col.val / 2) none := by
  have hev := memPort_offset_even hs ch.val r.val col.val
  have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hs ch.isLt r.isLt col.isLt
  have hMul : 2 * (p.offset ch.val r.val col.val / 2) = p.offset ch.val r.val col.val := by omega
  have hNotIn : ¬(lo ≤ p.offset ch.val r.val col.val ∧ p.offset ch.val r.val col.val < hi) := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : p.offset ch.val r.val col.val / 2 < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hMul,
      hNotIn, ↓reduceIte]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem read_poisonRanges_disjoint :
    ∀ (stages : List L2Range) (buf : Surface UInt16) {p : MemPort} {c h w : Nat},
      memPortStridesOk p c h w →
      (∀ r ∈ stages, r.disjoint { lo := p.base, hi := p.base + p.extent c h w } = true) →
      ∀ (ch : Fin c) (r : Fin h) (col : Fin w),
        (poisonRanges buf stages).getD (p.offset ch.val r.val col.val / 2) none =
          buf.getD (p.offset ch.val r.val col.val / 2) none
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | stg :: rest, buf, p, c, h, w, hs, hDisj, ch, r, col => by
    unfold poisonRanges
    rw [read_poisonRanges_disjoint rest (poisonRange buf stg.lo stg.hi) hs
      (fun s hsM => hDisj s (List.mem_cons_of_mem _ hsM)) ch r col]
    have hd := hDisj stg (List.mem_cons_self ..)
    unfold L2Range.disjoint at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    exact read_poisonRange_disjoint buf hs hd ch r col

-- ============================================================================
-- 2. Bridges, `LiveStateMatch` Invariant, and `ProgState` Frame Lemmas
-- ============================================================================

private theorem except_bind_ok_dag {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ok_dag {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem guardForbidOutputSurf_ok {α : Type} {forbid : Bool} {dst : MemRegion}
    {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if forbid = true then
            guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) msg >>= k
          else k ()) = .ok r) :
    (forbid = true → ∀ a sp, dst.target ≠ .outputSurf a sp) ∧ k () = .ok r := by
  cases forbid with
  | false => exact ⟨(fun hc => by cases hc), h⟩
  | true =>
    obtain ⟨_, hNoOut, hRest⟩ := except_bind_ok_dag h
    have hNoOut := guardOk_ok_dag hNoOut
    exact ⟨(fun _ a sp hEq => by rw [hEq] at hNoOut; cases hNoOut), hRest⟩

private theorem guardDims_ok_dag {c h w : Nat} {d : TensorDims} {msg : String}
    (hG : guardOk (c == d.c && h == d.h && w == d.w) msg = .ok ()) :
    c = d.c ∧ h = d.h ∧ w = d.w := by
  have hG := guardOk_ok_dag hG; simp only [Bool.and_eq_true, beq_iff_eq] at hG
  exact ⟨hG.1.1, hG.1.2, hG.2⟩

private theorem requireSome_ok_dag {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem requireNone_ok_dag {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

private theorem allCoords_true_dag (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := by
  unfold Machine.allCoords; simp only [List.all_eq_true, List.mem_range]
  intro ch hc r hr col hw; exact hf ch hc r hr col hw

private theorem binaryOp_ofWord_regValue_dag (op : PeBinOp) :
    Machine.BinaryOp.ofWord? op.regValue = some (peBinOpToMachine op) := by
  cases op <;> decide

theorem taskKind_eq_of_beq {a b : TaskKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem checkChainReg_sound_dag {ws : Array DecodedWrite} {addr : Nat}
    {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := F16Exact) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := by
  unfold checkChainReg at h; unfold Machine.chainConst
  cases expected with
  | none =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => rfl
    | some _ => simp [hfind] at h
  | some c =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => simp [hfind] at h
    | some w =>
      simp only [hfind] at h ⊢
      cases hval : (w.value != f16ToF32Bits c) with
      | true => simp [hval] at h
      | false =>
        have hveq : w.value = f16ToF32Bits c := by simpa [bne_iff_ne] using hval
        simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
        cases hwid : Machine.isWidenedF16 w.value with
        | false => simp [hwid] at h
        | true => simp [hveq, pure, Except.pure]

private theorem decodeDmaMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {lo hi rowA planeA : Nat} {dir : SurfaceDirection} {c h w : Nat} {label : String}
    {reg : MemRegion}
    (hOk : decodeDmaMemPort info ws lo hi rowA planeA dir c h w label = .ok reg) :
    memPortStridesOk reg.port c h w ∧ (dir = .output → ∀ a sp, reg.target ≠ .inputSurf a sp) := by
  unfold decodeDmaMemPort at hOk
  cases hLo : ws.find? (·.byteAddr == lo) <;> simp only [hLo] at hOk
  · cases hOk
  · cases hHi : ws.find? (·.byteAddr == hi) <;> simp only [hHi] at hOk
    · cases hOk
    · rename_i wLo wHi
      cases hSlot : wLo.barSlot <;> simp only [hSlot] at hOk
      · cases hOk
      · rename_i slot
        by_cases hSlotNe : (wHi.barSlot != some slot) = true
        · simp only [hSlotNe, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · simp only [hSlotNe, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hRw : ws.find? (·.byteAddr == rowA) with
          | none =>
            simp only [hRw] at hOk
            split at hOk
            · obtain ⟨row, _, hOk⟩ := except_bind_ok_dag hOk
              cases hPl : ws.find? (·.byteAddr == planeA) with
              | none =>
                simp only [hPl] at hOk
                split at hOk
                · obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                  obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                  obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                  have hStrOk := checkStrides_elim hStr
                  cases bt with
                  | surface s =>
                    dsimp only at hOk
                    split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · split at hOk
                      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                        subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                  | scratch sc =>
                    dsimp only at hOk
                    split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · split at hOk
                      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                        subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                  | kernel _ => cases hOk
                  | configZero => cases hOk
                · cases hOk
              | some wp =>
                simp only [hPl] at hOk
                obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                have hStrOk := checkStrides_elim hStr
                cases bt with
                | surface s =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                | scratch sc =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
            · cases hOk
          | some wr =>
            simp only [hRw] at hOk
            obtain ⟨row, _, hOk⟩ := except_bind_ok_dag hOk
            cases hPl : ws.find? (·.byteAddr == planeA) with
            | none =>
              simp only [hPl] at hOk
              split at hOk
              · obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                have hStrOk := checkStrides_elim hStr
                cases bt with
                | surface s =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                | scratch sc =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
              · cases hOk
            | some wp =>
              simp only [hPl] at hOk
              obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
              obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
              obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
              have hStrOk := checkStrides_elim hStr
              cases bt with
              | surface s =>
                dsimp only at hOk
                split at hOk
                · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                · split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                    subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
              | scratch sc =>
                dsimp only at hOk
                split at hOk
                · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                · split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                    subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
              | kernel _ => cases hOk
              | configZero => cases hOk

private theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {reg : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok reg) :
    memPortStridesOk reg.port c h w ∧ (∀ a sp, reg.target ≠ .inputSurf a sp) := by
  unfold decodeResMemPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨pVal, _, hOk⟩ := except_bind_ok_dag hOk
  by_cases hp : (pVal != 1) = true
  · simp only [hp, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
  · simp only [hp] at hOk
    by_cases hmL2 : (mode == portModeL2) = true
    · simp only [hmL2, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
      split at hOk
      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
        subst hOk; exact ⟨checkStrides_elim hStr, fun _ _ => by simp⟩
    · simp only [hmL2] at hOk
      by_cases hmDma : (mode == portModeDma) = true
      · simp only [hmDma, ↓reduceIte] at hOk
        obtain ⟨fmt, _, hOk⟩ := except_bind_ok_dag hOk
        split at hOk
        · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · have ⟨hs, hni⟩ := decodeDmaMemPort_props hOk
          exact ⟨hs, hni rfl⟩
      · simp only [hmDma] at hOk; cases hOk

/-- Validated positive dims and stride legality for a live `MemRegion`. -/
def RegionValid (reg : MemRegion) (d : TensorDims) : Prop :=
  0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ memPortStridesOk reg.port d.c d.h d.w

/-- Machine state `st` stores every element of mathematical tensor `t` inside `reg`. -/
def RegionMatches (st : ProgState) (reg : MemRegion) (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∃ buf, st.readBuf reg.target = .ok buf ∧
    ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col)

/-- Every element of tensor `t` is already a fixed point of `neNorm` (no `-0.0` or non-canonical NaNs). -/
def TensorNormed (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), neNorm (t ch r col) = t ch r col

-- ============================================================================
-- 2a. `neNorm` Fixed-Point Lemmas & `memRegionEquiv` Helpers
-- ============================================================================

private theorem u16_and_7c00_eq_imp_mod_ge {u : UInt16} (h : u &&& 0x7c00 = 0x7c00) :
    31744 ≤ u.toNat % 32768 := by
  have hassoc : (u &&& 0x7fff) &&& 0x7c00 = 0x7c00 := by
    rw [UInt16.and_assoc]
    change u &&& (0x7fff &&& 0x7c00) = 0x7c00
    exact h
  have hnat : ((u &&& 0x7fff) &&& 0x7c00).toNat = 31744 := by rw [hassoc]; rfl
  rw [UInt16.toNat_and] at hnat
  have hle : (u &&& 0x7fff).toNat &&& (0x7c00 : UInt16).toNat ≤ (u &&& 0x7fff).toNat :=
    Nat.and_le_left
  have hmod : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
    rw [UInt16.toNat_and]
    have hm : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem neNorm_eq_self_of_toNat {u : UInt16}
    (hne : u ≠ 0x8000) (hlt : u.toNat % 32768 < 31744) : neNorm u = u := by
  unfold neNorm
  have h1 : (u == 0x8000) = false := beq_eq_false_iff_ne.mpr hne
  have h2 : ((u &&& 0x7c00) == 0x7c00) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have := u16_and_7c00_eq_imp_mod_ge heq
    omega
  simp [h1, h2]

theorem neNorm_neNorm (u : UInt16) : neNorm (neNorm u) = neNorm u := by
  unfold neNorm
  by_cases h1 : u == 0x8000
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (u &&& 0x7c00) == 0x7c00
    · simp only [h2, ↓reduceIte]
      have h2eq : u &&& 0x7c00 = 0x7c00 := beq_iff_eq.mp h2
      have hne : u &&& 0xfc00 ≠ 0x8000 := by
        intro heq
        have hc : (u &&& 0xfc00) &&& 0x7c00 = 0x8000 &&& 0x7c00 := congrArg (· &&& 0x7c00) heq
        rw [UInt16.and_assoc] at hc
        change u &&& 0x7c00 = 0x0000 at hc
        rw [h2eq] at hc; cases hc
      have hfc : (u &&& 0xfc00) &&& 0x7c00 = 0x7c00 := by
        rw [UInt16.and_assoc]; exact h2eq
      have hfc2 : (u &&& 0xfc00) &&& 0xfc00 = u &&& 0xfc00 := by
        rw [UInt16.and_assoc]; rfl
      simp [beq_eq_false_iff_ne.mpr hne, hfc, hfc2]
    · simp [h1, h2]

theorem neNorm_neRelu (u : UInt16) : neNorm (neRelu u) = neRelu u := by
  unfold neRelu; dsimp only
  split
  · rfl
  · exact neNorm_neNorm u

private theorem neNorm_and_7fff_neNorm (u : UInt16) :
    neNorm (neNorm u &&& 0x7fff) = neNorm u &&& 0x7fff := by
  have hN := neNorm_neNorm u
  let x := neNorm u
  have hne : x &&& 0x7fff ≠ 0x8000 := by
    intro heq
    have hnat : (x &&& 0x7fff).toNat = 32768 := by rw [heq]; rfl
    rw [UInt16.toNat_and] at hnat
    have hm : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hnat
    have : x.toNat % 32768 < 32768 := Nat.mod_lt _ (by omega)
    omega
  unfold neNorm
  change (if (x &&& 0x7fff) == 0x8000 then 0x0000
    else if ((x &&& 0x7fff) &&& 0x7c00) == 0x7c00 then (x &&& 0x7fff) &&& 0xfc00
    else x &&& 0x7fff) = x &&& 0x7fff
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hinf : (x &&& 0x7fff) &&& 0x7c00 == 0x7c00
  · simp only [hinf, ↓reduceIte]
    have hx7c : x &&& 0x7c00 = 0x7c00 := by
      have h := beq_iff_eq.mp hinf
      rw [UInt16.and_assoc] at h
      exact h
    have hxne : x ≠ 0x8000 := by
      intro heq; rw [heq] at hx7c; cases hx7c
    have hN' : neNorm x = x := hN
    unfold neNorm at hN'
    simp only [beq_eq_false_iff_ne.mpr hxne, Bool.false_eq_true, ↓reduceIte, hx7c, beq_self_eq_true] at hN'
    have hcomm : (x &&& 0x7fff) &&& 0xfc00 = (x &&& 0xfc00) &&& 0x7fff := by
      rw [UInt16.and_assoc, UInt16.and_comm 0x7fff 0xfc00, ← UInt16.and_assoc]
    rw [hcomm, hN']
  · simp [hinf]

private theorem neNorm_of_isFiniteNormF16 {h : UInt16} (hf : isFiniteNormF16 h = true) :
    neNorm h = h := by
  unfold isFiniteNormF16 at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.2

theorem neNorm_neActOpDesc {op : NeActOpDesc} (hv : op.Valid) (u : UInt16) :
    neNorm (op.eval u) = op.eval u := by
  cases op with
  | copy => exact neNorm_neNorm u
  | relu => exact neNorm_neRelu u
  | relu6 =>
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split
    · rfl
    · split
      · rfl
      · exact neNorm_neNorm u
  | clip lo hi =>
    rcases hv with ⟨hlo, hhi, _⟩
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split
    · exact neNorm_of_isFiniteNormF16 hlo
    · split
      · exact neNorm_of_isFiniteNormF16 hhi
      · exact neNorm_neNorm u
  | abs => exact neNorm_and_7fff_neNorm u
  | sign =>
    dsimp only [NeActOpDesc.eval]
    split
    · rfl
    · split <;> rfl
  | threshold a =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | thresholdedRelu a =>
    dsimp only [NeActOpDesc.eval]
    split
    · rfl
    · exact neNorm_neNorm u
  | clampMax v =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | clampMin v =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | generalLut tbl preScale shift? => exact neNorm_lutTable_eval tbl preScale shift? u false

private theorem scaleRna_norm_bounds {m : Nat} (hm : m ≠ 0) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) ∧
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
  have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
  unfold scaleRna
  by_cases hge : (10 - (Nat.log2 m : Int)) ≥ 0
  · simp only [hge, ↓reduceIte]
    have hk : (10 - (Nat.log2 m : Int)).toNat = 10 - Nat.log2 m := by omega
    rw [hk]
    have h1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
      rw [← Nat.pow_add, show Nat.log2 m + (10 - Nat.log2 m) = 10 by omega]
    have h2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
      rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
    have hmul1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) ≤ m * 2 ^ (10 - Nat.log2 m) :=
      Nat.mul_le_mul_right _ hlo
    have hmul2 : m * 2 ^ (10 - Nat.log2 m) < 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    omega
  · simp only [hge, ↓reduceIte]
    have hk : (-(10 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 10 := by omega
    rw [hk]
    let s := Nat.log2 m - 10
    have hsPos : 0 < 2 ^ s := Nat.two_pow_pos s
    have h1 : 1024 * 2 ^ s = 2 ^ Nat.log2 m := by
      have : 1024 = 2 ^ 10 := by decide
      rw [this, ← Nat.pow_add, show 10 + s = Nat.log2 m by omega]
    have h2 : 2048 * 2 ^ s = 2 ^ (Nat.log2 m + 1) := by
      have : 2048 = 2 ^ 11 := by decide
      rw [this, ← Nat.pow_add, show 11 + s = Nat.log2 m + 1 by omega]
    have hdiv1 : 1024 ≤ (m + 2 ^ s / 2) / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le hsPos]; omega
    have hhalf : 2 ^ s / 2 ≤ 2 ^ s := Nat.div_le_self _ _
    have hdiv2 : (m + 2 ^ s / 2) / 2 ^ s < 2049 := by
      rw [Nat.div_lt_iff_lt_mul hsPos]; omega
    exact ⟨hdiv1, Nat.le_of_lt_succ hdiv2⟩

private theorem nat_toUInt16_toNat (n : Nat) : n.toUInt16.toNat = n % 65536 :=
  UInt16.toNat_ofNat

private theorem nat_testBit_add_two_pow_mul {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show i + (k - i - 1 + 1) = k by omega]
    have hmul : 2 ^ k * b = (2 * (2 ^ (k - i - 1) * b)) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod : (a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b)) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, show k + (i - k) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) b,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem neNorm_round16 (v : F16Exact) : neNorm (F16Exact.round16 v) = F16Exact.round16 v := by
  unfold F16Exact.round16
  by_cases hz : v.mag == 0
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hmagNe : v.mag ≠ 0 := by simpa using hz
    have ⟨hn1Lo, hn1Hi⟩ := scaleRna_norm_bounds hmagNe
    let sign : Nat := if v.neg then 0x8000 else 0
    have hsignCase : sign = 0 ∨ sign = 32768 := by cases v.neg <;> simp [sign]
    let n1 := scaleRna v.mag (10 - (Nat.log2 v.mag : Int))
    let e0 : Int := (Nat.log2 v.mag : Int) + v.exp
    have hne : ∀ (n : Nat) (e : Int), 1024 ≤ n → n < 2048 →
        neNorm (if e ≥ 16 then (sign + 0x7c00).toUInt16
          else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
          else
            let n2 := scaleRna n (e + 14)
            if n2 == 0 then 0 else (sign + n2).toUInt16) =
        (if e ≥ 16 then (sign + 0x7c00).toUInt16
          else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
          else
            let n2 := scaleRna n (e + 14)
            if n2 == 0 then 0 else (sign + n2).toUInt16) := by
      intro n e hnLo hnHi
      by_cases h16 : e ≥ 16
      · simp only [h16, ↓reduceIte]
        rcases hsignCase with hs | hs <;> simp [hs] <;> decide
      · simp only [h16, ↓reduceIte]
        by_cases hm14 : e ≥ -14
        · simp only [hm14, ↓reduceIte]
          let val : Nat := (e + 15).toNat * 1024 + (n - 1024)
          have hvalLo : 1024 ≤ val := by dsimp only [val]; omega
          have hvalHi : val < 31744 := by dsimp only [val]; omega
          have haddEq : sign + (e + 15).toNat * 1024 + (n - 1024) = sign + val := by
            dsimp only [val]; omega
          rw [haddEq]
          apply neNorm_eq_self_of_toNat
          · intro heq
            have hnat : (sign + val).toUInt16.toNat = 32768 := by rw [heq]; rfl
            rw [nat_toUInt16_toNat] at hnat
            rcases hsignCase with hs | hs <;> omega
          · rw [nat_toUInt16_toNat]
            rcases hsignCase with hs | hs <;> omega
        · simp only [hm14, ↓reduceIte]
          have hneg : ¬(e + 14 ≥ 0) := by omega
          have hn2Le : scaleRna n (e + 14) ≤ 1024 := by
            unfold scaleRna
            simp only [hneg, ↓reduceIte]
            let s := (-(e + 14)).toNat
            have hs1 : 1 ≤ s := by dsimp only [s]; omega
            have hpow : 2 ≤ 2 ^ s := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hs1
              simpa using this
            have hsPos : 0 < 2 ^ s := by omega
            have hlt : n + 2 ^ s / 2 < 1025 * 2 ^ s := by omega
            have hdiv := (Nat.div_lt_iff_lt_mul hsPos).mpr hlt
            exact Nat.le_of_lt_succ hdiv
          by_cases hn2z : scaleRna n (e + 14) == 0
          · simp only [hn2z, ↓reduceIte]; rfl
          · simp only [hn2z, Bool.false_eq_true, ↓reduceIte]
            have hn2Pos : 1 ≤ scaleRna n (e + 14) := by
              have : scaleRna n (e + 14) ≠ 0 := by simpa using hn2z
              omega
            apply neNorm_eq_self_of_toNat
            · intro heq
              have hnat : (sign + scaleRna n (e + 14)).toUInt16.toNat = 32768 := by rw [heq]; rfl
              rw [nat_toUInt16_toNat] at hnat
              rcases hsignCase with hs | hs <;> omega
            · rw [nat_toUInt16_toNat]
              rcases hsignCase with hs | hs <;> omega
    by_cases h2048 : n1 == 2048
    · simp only [n1] at h2048 ⊢
      simp only [h2048, ↓reduceIte]
      exact hne 1024 (e0 + 1) (by omega) (by omega)
    · simp only [n1] at h2048 ⊢
      simp only [h2048, Bool.false_eq_true, ↓reduceIte]
      have hn1Lt : n1 < 2048 := by
        have : n1 ≠ 2048 := by simpa [n1] using h2048
        omega
      exact hne n1 e0 hn1Lo hn1Lt

theorem neNorm_q15ToFp16 (a : MacAcc) : neNorm (q15ToFp16 a) = q15ToFp16 a := by
  unfold q15ToFp16
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i _ _ _ hvalNe
          have hmNe : a.val.natAbs ≠ 0 := by
            intro hc; apply hvalNe; simp [Int.natAbs_eq_zero.mp hc]
          dsimp only
          let sign : UInt16 := if a.val < 0 then 0x8000 else 0x0000
          have hsignCase : sign = 0x0000 ∨ sign = 0x8000 := by
            by_cases hlt : a.val < 0 <;> simp [sign, hlt]
          by_cases hm4 : a.val.natAbs < 4
          · simp only [hm4, ↓reduceIte]
            have hmCases : a.val.natAbs = 1 ∨ a.val.natAbs = 2 ∨ a.val.natAbs = 3 := by omega
            change neNorm (sign ||| (a.val.natAbs * 256).toUInt16) = sign ||| (a.val.natAbs * 256).toUInt16
            rcases hsignCase with hs | hs <;> rcases hmCases with h | h | h <;> (rw [hs, h]; decide)
          · simp only [hm4, ↓reduceIte]
            have hmGe4 : 4 ≤ a.val.natAbs := by omega
            let m := a.val.natAbs
            let k := Nat.log2 m
            have hkGe2 : 2 ≤ k :=
              (Nat.le_log2 hmNe).mpr (show 2 ^ 2 ≤ m by dsimp only [m]; omega)
            have hlo : 2 ^ k ≤ m := Nat.log2_self_le hmNe
            have hhi : m < 2 ^ (k + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
            have hstep : ∀ (exp mant : Nat), 1 ≤ exp → 1024 ≤ mant → mant < 2048 →
                neNorm (if exp ≥ 31 then sign ||| 0x7c00
                  else sign ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) =
                (if exp ≥ 31 then sign ||| 0x7c00
                  else sign ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) := by
              intro exp mant hexpGe1 hmLo hmHi
              by_cases h31 : exp ≥ 31
              · simp only [h31, ↓reduceIte]
                rcases hsignCase with hs | hs <;> simp [hs] <;> decide
              · simp only [h31, ↓reduceIte]
                have hexpLt : exp < 31 := by omega
                have hbody : (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16 =
                    (exp * 1024 + (mant - 1024)).toUInt16 := by
                  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  change ((exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16).toNat =
                    (exp * 1024 + (mant - 1024)).toUInt16.toNat
                  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, nat_toUInt16_toNat, nat_toUInt16_toNat,
                    nat_toUInt16_toNat]
                  have he1 : exp % 65536 = exp := Nat.mod_eq_of_lt (by omega)
                  have he2 : (10 : UInt16).toNat % 16 = 10 := by decide
                  have he3 : exp <<< 10 = exp * 1024 := Nat.shiftLeft_eq exp 10
                  have he4 : (exp * 1024) % 65536 = exp * 1024 := Nat.mod_eq_of_lt (by omega)
                  have hm1 : (mant - 1024) % 65536 = mant - 1024 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (exp * 1024 + (mant - 1024)) % 65536 = exp * 1024 + (mant - 1024) :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [he1, he2, he3, he4, hm1, hm2]
                  apply Nat.eq_of_testBit_eq; intro i
                  rw [Nat.testBit_or]
                  have hadd : exp * 1024 + (mant - 1024) = (mant - 1024) + 2 ^ 10 * exp := by
                    rw [show (2 ^ 10 : Nat) = 1024 by decide, Nat.mul_comm 1024 exp, Nat.add_comm]
                  by_cases hi : i < 10
                  · have hmul : (exp * 1024).testBit i = false := by
                      rw [show exp * 1024 = exp <<< 10 from he3.symm, Nat.testBit_shiftLeft]
                      simp [show ¬(10 ≤ i) by omega]
                    rw [hmul, Bool.false_or, hadd, nat_testBit_add_two_pow_mul (by omega : mant - 1024 < 2 ^ 10)]
                    simp [hi]
                  · have hlow : (mant - 1024).testBit i = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mant - 1024 < 2 ^ 10 by omega)
                        (Nat.pow_le_pow_right (by omega) (by omega)))
                    rw [hlow, Bool.or_false, hadd, nat_testBit_add_two_pow_mul (by omega : mant - 1024 < 2 ^ 10)]
                    simp only [hi, ↓reduceIte]
                    rw [show exp * 1024 = exp <<< 10 from he3.symm, Nat.testBit_shiftLeft]
                    simp [show 10 ≤ i by omega]
                rw [UInt16.or_assoc, hbody]
                let val := exp * 1024 + (mant - 1024)
                have hvalLo : 1024 ≤ val := by dsimp only [val]; omega
                have hvalHi : val < 31744 := by dsimp only [val]; omega
                have hSignOr : (sign ||| val.toUInt16).toNat = sign.toNat + val := by
                  rw [UInt16.toNat_or, nat_toUInt16_toNat, Nat.mod_eq_of_lt (by omega : val < 65536)]
                  rcases hsignCase with hs | hs
                  · simp [hs]
                  · rw [hs]
                    change (32768 ||| val) = 32768 + val
                    apply Nat.eq_of_testBit_eq; intro i
                    rw [Nat.testBit_or]
                    have hadd : 32768 + val = val + 2 ^ 15 * 1 := by omega
                    rw [hadd, nat_testBit_add_two_pow_mul (by omega : val < 2 ^ 15)]
                    by_cases hi : i < 15
                    · have h32 : (32768 : Nat).testBit i = false := by
                        rw [show (32768 : Nat) = 1 <<< 15 by decide, Nat.testBit_shiftLeft]
                        simp [show ¬(15 ≤ i) by omega]
                      simp [hi, h32]
                    · have hv0 : val.testBit i = false :=
                        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show val < 2 ^ 15 by omega)
                          (Nat.pow_le_pow_right (by omega) (by omega)))
                      simp only [hi, ↓reduceIte, hv0, Bool.or_false]
                      rw [show (32768 : Nat) = 1 <<< 15 by decide, Nat.testBit_shiftLeft]
                      simp [show 15 ≤ i by omega]
                apply neNorm_eq_self_of_toNat
                · intro heq
                  have hnat : (sign ||| val.toUInt16).toNat = 32768 := by rw [heq]; rfl
                  rw [hSignOr] at hnat
                  rcases hsignCase with hs | hs <;> simp [hs] at hnat <;> omega
                · rw [hSignOr]
                  rcases hsignCase with hs | hs <;> simp [hs] <;> omega
            by_cases hk10 : k ≤ 10
            · have hk10' : k ≤ 10 := hk10
              simp only [k, m] at hk10 ⊢
              simp only [hk10, ↓reduceIte]
              have hsh : m <<< (10 - k) = m * 2 ^ (10 - k) := Nat.shiftLeft_eq m (10 - k)
              have h1 : 2 ^ k * 2 ^ (10 - k) = 1024 := by
                rw [← Nat.pow_add, show k + (10 - k) = 10 by omega]
              have h2 : 2 ^ (k + 1) * 2 ^ (10 - k) = 2048 := by
                rw [← Nat.pow_add, show k + 1 + (10 - k) = 11 by omega]
              have hmLo : 1024 ≤ m <<< (10 - k) := by
                rw [hsh]; have := Nat.mul_le_mul_right (2 ^ (10 - k)) hlo; omega
              have hmHi : m <<< (10 - k) < 2048 := by
                rw [hsh]; have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (10 - k)); omega
              exact hstep (k - 1) (m <<< (10 - k)) (by omega) hmLo hmHi
            · have hk10' : ¬(k ≤ 10) := hk10
              simp only [k, m] at hk10 ⊢
              simp only [hk10, ↓reduceIte]
              let s := k - 10
              have hsGe1 : 1 ≤ s := by dsimp only [s]; omega
              have hsPos : 0 < 2 ^ s := Nat.two_pow_pos s
              have h1 : 1024 * 2 ^ s = 2 ^ k := by
                have : 1024 = 2 ^ 10 := by decide
                rw [this, ← Nat.pow_add, show 10 + s = k by dsimp only [s]; omega]
              have h2 : 2048 * 2 ^ s = 2 ^ (k + 1) := by
                have : 2048 = 2 ^ 11 := by decide
                rw [this, ← Nat.pow_add, show 11 + s = k + 1 by dsimp only [s]; omega]
              have hrEq : (m + 1 <<< (s - 1)) >>> s = (m + 2 ^ (s - 1)) / 2 ^ s := by
                rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
              have h2pow : 2 ^ (s - 1) < 2 ^ s :=
                Nat.pow_lt_pow_right (by omega) (by omega)
              have hrLo : 1024 ≤ (m + 1 <<< (s - 1)) >>> s := by
                rw [hrEq, Nat.le_div_iff_mul_le hsPos, h1]
                exact Nat.le_trans hlo (Nat.le_add_right m _)
              have hrHi : (m + 1 <<< (s - 1)) >>> s ≤ 2048 := by
                have : (m + 2 ^ (s - 1)) / 2 ^ s < 2049 := by
                  rw [Nat.div_lt_iff_lt_mul hsPos, show 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s by omega, h2]; omega
                rw [hrEq]; exact Nat.le_of_lt_succ this
              by_cases hr2048 : ((m + 1 <<< (s - 1)) >>> s) == 2048
              · simp only [s, k, m] at hr2048 ⊢
                simp only [hr2048, ↓reduceIte]
                exact hstep (k - 1 + 1) 1024 (by omega) (by omega) (by omega)
              · simp only [s, k, m] at hr2048 ⊢
                simp only [hr2048, Bool.false_eq_true, ↓reduceIte]
                have hrLt : (m + 1 <<< (s - 1)) >>> s < 2048 := by
                  have : (m + 1 <<< (s - 1)) >>> s ≠ 2048 := by simpa [s, k, m] using hr2048
                  omega
                exact hstep (k - 1) ((m + 1 <<< (s - 1)) >>> s) (by omega) hrLo hrLt

theorem neNorm_evalDagUnaryOp {op : DagNodeOp} (hv : op.Valid) (u : UInt16) :
    neNorm (evalDagUnaryOp op u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs => exact neNorm_round16 _
  | peSquare => exact neNorm_round16 _
  | peChain _ _ _ => exact neNorm_round16 _
  | neAct actOp => exact neNorm_neActOpDesc hv u

theorem neNorm_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    neNorm (peF16Binary op a b) = peF16Binary op a b := by
  exact neNorm_round16 _

theorem neNorm_convActDesc {act : ConvActDesc} (hv : act.Valid) {u : UInt16}
    (hu : neNorm u = u) : neNorm (act.eval u) = act.eval u := by
  cases act with
  | none => exact hu
  | relu => exact neNorm_neRelu u
  | lut actOp =>
    cases actOp with
    | generalLut tbl preScale _ => exact neNorm_lutTable_eval tbl preScale none u true
    | copy | relu | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _
    | clampMax _ | clampMin _ => exact neNorm_neActOpDesc hv.1 u

theorem neNorm_evalPePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : PePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    neNorm (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) =
    evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox := by
  unfold evalPePoolPixel
  cases kind with
  | max =>
    dsimp only
    split
    · rfl
    · exact neNorm_round16 _
  | avg excl =>
    dsimp only
    generalize (if excl then
      (List.range kh).foldl (fun c ky =>
        if 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
           ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin : Int) then c + 1 else c) 0 *
      (List.range kw).foldl (fun c kx =>
        if 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
           ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win : Int) then c + 1 else c) 0
    else kh * kw) = cnt
    split
    · rfl
    · exact neNorm_round16 _

theorem neNorm_nePoolScaleMul (f16Sum scaleBits : UInt16) :
    neNorm (nePoolScaleMul f16Sum scaleBits) = nePoolScaleMul f16Sum scaleBits := by
  unfold nePoolScaleMul
  split
  · split
    · rfl
    · have hsign : ∀ w : UInt16, (w &&& 0x8000) = 0x0000 ∨ (w &&& 0x8000) = 0x8000 := by
        intro w
        have hlt : (w &&& 0x8000).toNat = 0 ∨ (w &&& 0x8000).toNat = 32768 := by
          rw [UInt16.toNat_and]
          have hm : (0x8000 : UInt16).toNat = 2 ^ 15 := by decide
          rw [hm]
          by_cases hb : w.toNat.testBit 15 = true
          · right
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hk : 15 = k
            · subst hk; simp [hb]
            · simp [hk]
          · left
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hk : 15 = k
            · subst hk; simp [hb]
            · simp [hk]
        rcases hlt with h0 | h1
        · left; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        · right; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
      rcases hsign (f16Sum ^^^ scaleBits) with hs | hs <;> rw [hs] <;> decide
  · exact neNorm_round16 _

theorem neNorm_evalNePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : NePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    neNorm (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) =
    evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | max =>
    dsimp only
    have hInner : ∀ (iy : Nat) (ys : List Nat) (acc : Option UInt16),
        (∀ z, acc = some z → neNorm z = z) →
        ∀ z, (ys.foldl (fun accX kx =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win : Int) then
            let v := neNorm (readIn ch iy ixInt.toNat)
            match accX with
            | none => some v
            | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
          else accX) acc) = some z → neNorm z = z := by
      intro iy ys
      induction ys with
      | nil => intro acc hA z hz; exact hA z hz
      | cons kx ks ihY =>
        intro acc hA z hz
        apply ihY _ _ z hz
        intro q hq
        dsimp only at hq
        split at hq
        · cases acc with
          | none => cases hq; exact neNorm_neNorm _
          | some cur =>
            cases hq
            split
            · exact neNorm_neNorm _
            · exact hA cur rfl
        · exact hA q hq
    have hFoldInv : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun accY ky =>
          let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
          if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
            let iy := iyInt.toNat
            (List.range kw).foldl (fun accX kx =>
              let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
              if 0 ≤ ixInt ∧ ixInt < (win : Int) then
                let v := neNorm (readIn ch iy ixInt.toNat)
                match accX with
                | none => some v
                | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
              else accX) accY
          else accY) init) = some u → neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hInit u hu; exact hInit u hu
      | cons ky rest ih =>
        intro init hInit u hu
        apply ih _ _ u hu
        intro w hw
        dsimp only at hw
        split at hw
        · exact hInner _ (List.range kw) init hInit w hw
        · exact hInit w hw
    cases hb : (List.range kh).foldl _ none with
    | none => rfl
    | some u => exact hFoldInv (List.range kh) none (fun _ hc => by cases hc) u hb
  | avg scaleBits =>
    exact neNorm_nePoolScaleMul _ scaleBits

private theorem neNorm_evalPeRedPostOp (postOp : Nat) (acc : F16Exact) :
    neNorm (evalPeRedPostOp postOp acc) = evalPeRedPostOp postOp acc := by
  unfold evalPeRedPostOp
  match postOp with
  | 0 => exact neNorm_round16 acc
  | 1 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x7c00 = 0x7c00)
    | some t => exact neNorm_round16 _
  | 2 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x7c00 = 0x7c00)
    | some t =>
      rcases t with ⟨neg, f, e⟩
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact neNorm_round16 _
      · simp only [↓reduceIte]; exact (by decide : neNorm 0x0000 = 0x0000)
  | 3 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x0000 = 0x0000)
    | some t => exact neNorm_round16 _
  | _ + 4 => exact (by decide : neNorm 0x0000 = 0x0000)

theorem neNorm_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    neNorm (evalPeReduceCell sH sD w kind readIn) =
    evalPeReduceCell sH sD w kind readIn := by
  unfold evalPeReduceCell
  split
  · dsimp only
    cases (List.range sH).foldl (fun accH h =>
      (List.range sD).foldl (fun accD d =>
        (List.range w).foldl (fun accX x =>
          let v := F16Exact.ofBits (readIn h d x)
          match accX with
          | none => some v
          | some cur =>
            some (if (kind.reducer == 2) = true then (if cur.le v = true then v else cur)
                  else (if v.le cur = true then v else cur))) accD) accH) none with
    | none => rfl
    | some best => exact neNorm_round16 best
  · exact neNorm_evalPeRedPostOp _ _

theorem neNorm_evalNeChannelReducePixel (cin : Nat) (kind : NeChannelReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) (oy ox : Nat) :
    neNorm (evalNeChannelReducePixel cin kind readIn oy ox) =
    evalNeChannelReducePixel cin kind readIn oy ox := by
  unfold evalNeChannelReducePixel
  cases kind with
  | max =>
    dsimp only
    have hFold : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun acc ch =>
          let v := neNorm (readIn ch oy ox)
          match acc with
          | none => some v
          | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)) init) = some u →
          neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hI u hu; exact hI u hu
      | cons ch rest ih =>
        intro init hI u hu
        apply ih _ _ u hu
        intro w hw; dsimp only at hw
        cases init with
        | none => cases hw; exact neNorm_neNorm _
        | some cur =>
          cases hw; split
          · exact neNorm_neNorm _
          · exact hI cur rfl
    cases hb : (List.range cin).foldl _ none with
    | none => rfl
    | some u => exact hFold (List.range cin) none (fun _ hc => by cases hc) u hb
  | min =>
    dsimp only
    have hFold : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun acc ch =>
          let v := neNorm (readIn ch oy ox)
          match acc with
          | none => some v
          | some cur => some (if f16Ord v ≤ f16Ord cur then v else cur)) init) = some u →
          neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hI u hu; exact hI u hu
      | cons ch rest ih =>
        intro init hI u hu
        apply ih _ _ u hu
        intro w hw; dsimp only at hw
        cases init with
        | none => cases hw; exact neNorm_neNorm _
        | some cur =>
          cases hw; split
          · exact neNorm_neNorm _
          · exact hI cur rfl
    cases hb : (List.range cin).foldl _ none with
    | none => rfl
    | some u => exact hFold (List.range cin) none (fun _ hc => by cases hc) u hb
  | sum scaleBits =>
    exact neNorm_nePoolScaleMul _ scaleBits

private theorem memLayout_eq_of_beq {a b : MemLayout} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem memTarget_eq_of_beq {a b : MemTarget} (h : (a == b) = true) : a = b := by
  cases a with
  | inputSurf a1 s1 =>
    cases b with
    | inputSurf a2 s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp (show (a1 == a2) = true from h.1), beq_iff_eq.mp (show (s1 == s2) = true from h.2)]
    | _ => cases h
  | outputSurf a1 s1 =>
    cases b with
    | outputSurf a2 s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp (show (a1 == a2) = true from h.1), beq_iff_eq.mp (show (s1 == s2) = true from h.2)]
    | _ => cases h
  | l2 => cases b <;> first | rfl | cases h
  | scratch s1 =>
    cases b with
    | scratch s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem pePoolKind_eq_of_beq {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 =>
    cases b with
    | avg e2 =>
      simp only [BEq.beq, instBEqPePoolKind.beq] at h
      rw [beq_iff_eq.mp (show (e1 == e2) = true from h)]
    | _ => cases h

private theorem nePoolKind_eq_of_beq {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 =>
    cases b with
    | avg s2 =>
      simp only [BEq.beq, instBEqNePoolKind.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem peReduceKind_eq_of_beq {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 p1 po1 sc1 ep1 =>
  cases b with | mk r2 p2 po2 sc2 ep2 =>
  change instBEqPeReduceKind.beq ⟨r1, p1, po1, sc1, ep1⟩ ⟨r2, p2, po2, sc2, ep2⟩ = true at h
  unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem neChannelReduceKind_eq_of_beq {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | min => cases b <;> first | rfl | cases h
  | sum s1 =>
    cases b with
    | sum s2 =>
      simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

theorem memRegionEquiv_elim {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) :
    a.target = b.target ∧ a.port.layout = b.port.layout ∧ a.port.base = b.port.base ∧
    (d.h = 1 ∨ a.port.rowStride = b.port.rowStride) ∧
    (d.c = 1 ∨ a.port.chanStride = b.port.chanStride) := by
  unfold memRegionEquiv at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨memTarget_eq_of_beq h.1.1.1.1, memLayout_eq_of_beq h.1.1.1.2, beq_iff_eq.mp h.1.1.2,
    h.1.2.imp beq_iff_eq.mp beq_iff_eq.mp, h.2.imp beq_iff_eq.mp beq_iff_eq.mp⟩

theorem memRegionEquiv_symm {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) : memRegionEquiv d b a = true := by
  obtain ⟨ht, hl, hb, hr, hc⟩ := memRegionEquiv_elim h
  have htB : (b.target == a.target) = true := by
    rw [ht]; cases b.target <;> simp [BEq.beq, instBEqMemTarget.beq]
  have hlB : (b.port.layout == a.port.layout) = true := by
    rw [hl]; cases b.port.layout <;> rfl
  unfold memRegionEquiv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨htB, hlB⟩, hb.symm⟩, hr.imp id Eq.symm⟩, hc.imp id Eq.symm⟩

theorem memRegionEquiv_offset {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) {ch y x : Nat}
    (hch : ch < d.c) (hy : y < d.h) :
    a.port.offset ch y x = b.port.offset ch y x := by
  obtain ⟨_, _, hBase, hRow, hChan⟩ := memRegionEquiv_elim h
  unfold MemPort.offset
  have hC : ch * a.port.chanStride = ch * b.port.chanStride := by
    rcases hChan with hc1 | hce
    · have : ch = 0 := by omega
      simp [this]
    · rw [hce]
  have hR : y * a.port.rowStride = y * b.port.rowStride := by
    rcases hRow with hh1 | hre
    · have : y = 0 := by omega
      simp [this]
    · rw [hre]
  rw [hBase, hC, hR]

theorem memRegionEquiv_regionMatches {st : ProgState} {a b : MemRegion} {d : TensorDims}
    {t : Tensor UInt16 d} (hEq : memRegionEquiv d a b = true)
    (hM : RegionMatches st b d t) : RegionMatches st a d t := by
  obtain ⟨hTgt, _, _, _, _⟩ := memRegionEquiv_elim hEq
  rcases hM with ⟨buf, hRead, hElem⟩
  exact ⟨buf, hTgt ▸ hRead, fun ch r col => by
    rw [memRegionEquiv_offset hEq ch.isLt r.isLt]; exact hElem ch r col⟩

/-- Core multi-task translation-validation invariant. -/
def LiveStateMatch (out0 : ValidatedSurface) (vEnv : DagEnv) (loc : LiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  ∀ v reg d normed, (v, reg, d, normed) ∈ loc →
    RegionValid reg d ∧
    ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ ∧ RegionMatches st reg d t ∧
      (normed = true → TensorNormed d t)

private theorem lookupLoc_mem {loc : LiveLocMap} {v : ValueId} {reg : MemRegion}
    {d : TensorDims} {normed : Bool}
    (h : lookupLoc loc v = some (reg, d, normed)) : (v, reg, d, normed) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat}
    {loc : LiveLocMap} (h : checkDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → regionDisjointFromWrite dst d reg dl = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkDisjointAll at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h
    intro v reg dl normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact guardOk_ok_dag h1
    · exact ih hrest v reg dl normed hm'

private theorem checkStagesDisjointRange_elim {liveRange : L2Range} {v : ValueId} {tid : Nat}
    {stages : List L2Range} (h : checkStagesDisjointRange liveRange v tid stages = .ok ()) :
    ∀ r ∈ stages, r.disjoint liveRange = true := by
  induction stages with
  | nil => intro _ hm; cases hm
  | cons s rest ih =>
    unfold checkStagesDisjointRange at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact guardOk_ok_dag h1
    · exact ih hrest r hm'

theorem checkStageDisjointAll_elim {stages : List L2Range} {tid : Nat} {loc : LiveLocMap}
    (h : checkStageDisjointAll stages tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → reg.target = .l2 →
      ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dl.c dl.h dl.w } = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkStageDisjointAll at h
    intro v reg dl normed hm hL2
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      simp only [hL2] at h
      obtain ⟨_, h1, _⟩ := except_bind_ok_dag h
      exact checkStagesDisjointRange_elim h1
    · cases hrt : r.target <;> simp only [hrt] at h
      · exact ih h v reg dl normed hm' hL2
      · exact ih h v reg dl normed hm' hL2
      · obtain ⟨_, _, hrest⟩ := except_bind_ok_dag h; exact ih hrest v reg dl normed hm' hL2
      · exact ih h v reg dl normed hm' hL2

private theorem regionMatches_poisonL2 {st : ProgState} {reg : MemRegion} {d : TensorDims}
    {t : Tensor UInt16 d} {stages : List L2Range}
    (hRegV : RegionValid reg d) (hM : RegionMatches st reg d t)
    (hDisj : reg.target = .l2 →
      ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) :
    RegionMatches { st with l2 := poisonRanges st.l2 stages } reg d t := by
  rcases hM with ⟨buf, hRead, hElem⟩
  cases ht : reg.target with
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    exact ⟨buf, by simpa [ProgState.readBuf, ht] using hRead, hElem⟩
  | l2 =>
    simp only [ProgState.readBuf, ht, Except.ok.injEq] at hRead; subst hRead
    exact ⟨poisonRanges st.l2 stages, by simp [ProgState.readBuf, ht], fun ch r col => by
      rw [read_poisonRanges_disjoint stages st.l2 hRegV.2.2.2 (hDisj ht) ch r col]
      exact hElem ch r col⟩

private theorem checkL2Pairwise_mem {a b : L2Access} {rest : List L2Access}
    (h : checkL2Pairwise a rest = .ok ()) (hm : b ∈ rest)
    (hw : a.isWrite = true ∨ b.isWrite = true) : a.range.disjoint b.range = true := by
  induction rest with
  | nil => cases hm
  | cons x xs ih =>
    unfold checkL2Pairwise at h
    split at h
    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag h; cases hE
    · rename_i hok
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hwb : (a.isWrite || b.isWrite) = true := by cases hw <;> simp [*]
        cases hd : a.range.disjoint b.range
        · exfalso; apply hok; simp [hwb, hd]
        · rfl
      · exact ih h hm'

private theorem checkIntraTaskL2_append {xs ys : List L2Access}
    (h : checkIntraTaskL2 (xs ++ ys) = .ok ()) {a b : L2Access}
    (ha : a ∈ xs) (hb : b ∈ ys) (hw : a.isWrite = true ∨ b.isWrite = true) :
    a.range.disjoint b.range = true := by
  induction xs with
  | nil => cases ha
  | cons x xs' ih =>
    simp only [List.cons_append, checkIntraTaskL2] at h
    obtain ⟨_, hp, hrest⟩ := except_bind_ok_dag h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact checkL2Pairwise_mem hp (List.mem_append_right _ hb) hw
    · exact ih hrest ha'

private theorem decodeResStage_none_of_l2 {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeResStage ws isNeAct dst c w th label = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm

private theorem decodeNeConvResStage_none_of_l2 {ws : Array DecodedWrite}
    {dst : MemRegion} {f effOcg fat th : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeNeConvResStage ws dst f effOcg fat th label = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeNeConvResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm

private theorem alignUp_ge_pos {n k : Nat} (hk : 0 < k) : n ≤ alignUp n k := by
  unfold alignUp
  have hne : (k == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem convPhaseTapSlots_mem_lt {kh kw sy sx tp : Nat}
    (hMem : some tp ∈ (convPhaseTapSlots kh kw sy sx).toList) :
    tp / kw < kh ∧ tp % kw < kw ∧ tp < kh * kw := by
  unfold convPhaseTapSlots at hMem
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨p, _, q, _, r, _, c, _, hIf⟩
  split at hIf
  · rename_i hCond
    cases hIf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨hky, hkx⟩
    have hkwPos : 0 < kw := Nat.lt_of_le_of_lt (Nat.zero_le _) hkx
    have hDiv : ((r * sy + p) * kw + (c * sx + q)) / kw = r * sy + p := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_div hkwPos, Nat.div_eq_of_lt hkx, Nat.add_zero]
    have hMod : ((r * sy + p) * kw + (c * sx + q)) % kw = c * sx + q := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_mod, Nat.mod_eq_of_lt hkx]
    have hProd : (r * sy + p) * kw + (c * sx + q) < kh * kw := by
      have h1 : (r * sy + p + 1) * kw ≤ kh * kw := Nat.mul_le_mul_right kw hky
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact ⟨by rw [hDiv]; exact hky, by rw [hMod]; exact hkx, hProd⟩
  · cases hIf

private theorem list_foldl_congr {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

private theorem array_foldl_congr {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr h

/-- Congruence lemma for `evalNeConvPixel`, bridging cropped hardware extents (`hinReg`/`winReg`),
    `zeroNormF16` sparse weights, `ProgState` buffer reads, `Tensor UInt16`, and `TensorVal UInt16`. -/
theorem evalNeConvPixel_congr
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox := by
  unfold evalNeConvPixel
  dsimp only
  rw [hBias]
  congr 1
  apply list_foldl_congr
  intro accCi ci hci
  rw [List.mem_range] at hci
  apply array_foldl_congr
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, htpLt⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only
    have hby := hBoundY (tp / kw) hky
    have hbx := hBoundX (tp % kw) hkx
    have hEqX :
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
          then readIn1 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) =
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)
          then readIn2 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) := by
      by_cases h1 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
          0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have h2y := hby.mp ⟨h1.1, h1.2.1⟩
        have h2x := hbx.mp ⟨h1.2.2.1, h1.2.2.2⟩
        have h2 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int) :=
          ⟨h2y.1, h2y.2, h2x.1, h2x.2⟩
        simp only [h1, h2]
        exact hRead ci hci _ (by omega) _ (by omega)
      · have h2 : ¬(0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)) := by
          intro h2'
          have h1y := hby.mpr ⟨h2'.1, h2'.2.1⟩
          have h1x := hbx.mpr ⟨h2'.2.2.1, h2'.2.2.2⟩
          exact h1 ⟨h1y.1, h1y.2, h1x.1, h1x.2⟩
        simp only [h1, h2, ↓reduceIte]
    rw [hEqX, hWeight ci hci tp htpLt]

private theorem macProd_zeroNorm (x w : UInt16) :
    macProd x (zeroNormF16 w) = macProd x w := by
  unfold zeroNormF16
  split
  · rename_i hz
    unfold macProd
    simp [hz]
  · rfl

private theorem weightsMatch_macProd {a b : Array UInt16} (h : weightsMatch a b = true)
    (idx : Nat) (x : UInt16) :
    macProd x (a.getD idx 0x0000) = macProd x (b.getD idx 0x0000) := by
  unfold weightsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hsz, hall⟩
  by_cases hi : idx < a.size
  · have hEq := hall idx hi
    rw [← macProd_zeroNorm x (a.getD idx 0x0000), hEq, macProd_zeroNorm]
  · have h1 : a.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have h2 : b.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]

private theorem convHinReg_le (h kh sy pt ho : Nat) : convHinReg h kh sy pt ho ≤ h := by
  unfold convHinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convWinReg_le (w kw sx pl wo : Nat) : convWinReg w kw sx pl wo ≤ w := by
  unfold convWinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convHinReg_bound_iff {h kh sy pt ho oy ky : Nat}
    (hsy : sy = 1 ∨ sy = 2) (hoy : oy < ho) (hky : ky < kh) :
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (convHinReg h kh sy pt ho : Int)) ↔
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (h : Int)) := by
  unfold convHinReg
  rcases hsy with rfl | rfl
  · simp
  · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hAlign : kh ≤ alignUp kh 2 := alignUp_ge_pos (by omega)
    have hle : oy * 2 ≤ (ho - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
    omega

private theorem convWinReg_bound_iff {w kw sx pl wo ox kx : Nat}
    (hsx : sx = 1 ∨ sx = 2) (hox : ox < wo) (hkx : kx < kw) :
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (convWinReg w kw sx pl wo : Int)) ↔
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (w : Int)) := by
  unfold convWinReg
  rcases hsx with rfl | rfl
  · simp
  · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hAlign : kw ≤ alignUp kw 2 := alignUp_ge_pos (by omega)
    have hle : ox * 2 ≤ (wo - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
    omega

private theorem writeRegion_preserves_disjoint (buf : Surface UInt16)
    {dst live : MemRegion} {d dl : TensorDims} {t : Tensor UInt16 dl}
    (hDstV : RegionValid dst d) (hLiveV : RegionValid live dl)
    (hRange : dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.base ∨
              live.port.base + live.port.extent dl.c dl.h dl.w ≤ dst.port.base)
    (hMatch : ∀ (ch : Fin dl.c) (r : Fin dl.h) (col : Fin dl.w),
      buf.getD (live.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin dl.c) (r : Fin dl.h) (col : Fin dl.w) :
    (writeRegion buf dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val).getD
      (live.port.offset ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
  have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
  have hDisjB : live.port.offset ch.val r.val col.val < dst.port.base ∨
      dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.offset ch.val r.val col.val := by omega
  rw [read_writeRegion_disjoint buf hDstV.2.2.2 hDstV.1 hDstV.2.1 hDstV.2.2.1 hbEv hDisjB val]
  exact hMatch ch r col

/-- Preservation of `inputs` and `outputs` outside the written region of a single task step. -/
def OutputsPreservedOutside (out0 : ValidatedSurface) (dst : MemRegion) (d : TensorDims)
    (st st' : ProgState) : Prop :=
  st'.inputs = st.inputs ∧
  ((∀ a sp, dst.target ≠ .outputSurf a sp) → st'.outputs = st.outputs) ∧
  ∀ y y', st.outputs = #[(out0, y)] → st'.outputs = #[(out0, y')] →
    ∀ b, b % 2 = 0 →
      dst.port.coordOf d.c d.h d.w b = none →
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false →
      y'.getD (b / 2) none = y.getD (b / 2) none

private theorem writeBuf_step {st : ProgState} {out0 : ValidatedSurface}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    {dst : MemRegion} {d : TensorDims}
    (hDstV : RegionValid dst d)
    (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (t : Tensor UInt16 d) (val : Nat → Nat → Nat → Option UInt16)
    (hVal : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), val ch.val r.val col.val = some (t ch r col)) :
    ∃ st', st.writeBuf dst.target dst.port d.c d.h d.w val = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d t ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  rcases hOuts with ⟨y0, hy0⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeRegion y0 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by unfold ProgState.writeBuf; rw [hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same y0 hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv hCoord hRow => by
        rw [hy0] at hy1
        have hy1' : y0 = y1 := by simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | outputSurf a2 sp2 =>
      simp only [ProgState.readBuf, hlt, hy0] at hRead
      by_cases ha : out0.sect.addr == a2
      · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
        simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [ht, hlt, targetsAlias, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'],
          writeRegion_preserves_disjoint y0 hDstV hLiveV hDisj hMatch val⟩
      · simp [ha] at hRead
  | l2 =>
    let l2' := writeRegion st.l2 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with l2 := l2' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', l2'], ⟨y0, hy0⟩,
      ⟨l2', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.l2 hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by
          have hEq : #[(out0, y1)] = #[(out0, y2)] := hy1.symm.trans hy2
          simpa using hEq
        subst this; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨l2', by simp [ProgState.readBuf, hlt, st'],
        fun ch r col => writeRegion_preserves_disjoint st.l2 hDstV hLiveV hDisj hMatch val ch r col⟩
  | scratch sz =>
    let sc' := writeRegion st.scratch dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', sc'], ⟨y0, hy0⟩,
      ⟨sc', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.scratch hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by
          have hEq : #[(out0, y1)] = #[(out0, y2)] := hy1.symm.trans hy2
          simpa using hEq
        subst this; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | scratch _ =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'],
        fun ch r col => writeRegion_preserves_disjoint st.scratch hDstV hLiveV hDisj hMatch val ch r col⟩

-- ============================================================================
-- 3. Single-Task & Multi-Task Step Soundness
-- ============================================================================

theorem validateDagOneSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {d : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 d}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg d t)
    (hVal : validateDagOneSrc info out0 ws known isNeAct d srcReg taskId = .ok (dst, stages))
    (f : UInt16 → UInt16) :
    RegionValid dst d ∧
    ∃ st', Machine.stepOneSrc info ws known isNeAct f st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d (fun ch r col => f (t ch r col)) ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagOneSrc at hVal
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hcd, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal1⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrcEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hOutMatch, hVal4⟩ := except_bind_ok_dag hVal3
  have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨srcStage?, hDecSrcSt, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨dstStage?, hDecDstSt, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal7
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst d := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc, hSrcElem⟩
  have hAllRead : Machine.allCoords d.c d.h d.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch
    (fun ch r col => f (t ch r col))
    (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f)
    (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent d.c d.h d.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : oneSrcL2Accesses src dst d.c d.h d.w (some r) none =
          ((l2AccessOfRegion src d.c d.h d.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp [oneSrcL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent d.c d.h d.w)) true ∈
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepOneSrc
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok,
        hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hv, bne_self_eq_false, hDecSrc, hDecDst, hSrcDstDisj,
        hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

private theorem bcast_read_region {reg : MemRegion} {d dout : TensorDims} {t : Tensor UInt16 d}
    (hb : BcastValid d dout) {buf : Surface UInt16}
    (hElem : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    buf.getD (reg.port.offset (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
      (Machine.bcastIdx d.w col.val) / 2) none = some (t.bget hb ch r col) := by
  have hcB : Machine.bcastIdx d.c ch.val < d.c := by
    unfold Machine.bcastIdx; split
    · exact hb.1
    · next hne => have : d.c = dout.c := hb.2.2.2.1.resolve_left (by simpa using hne); omega
  have hrB : Machine.bcastIdx d.h r.val < d.h := by
    unfold Machine.bcastIdx; split
    · exact hb.2.1
    · next hne => have : d.h = dout.h := hb.2.2.2.2.1.resolve_left (by simpa using hne); omega
  have hwB : Machine.bcastIdx d.w col.val < d.w := by
    unfold Machine.bcastIdx; split
    · exact hb.2.2.1
    · next hne => have : d.w = dout.w := hb.2.2.2.2.2.resolve_left (by simpa using hne); omega
  exact hElem ⟨_, hcB⟩ ⟨_, hrB⟩ ⟨_, hwB⟩

theorem validateDagTwoSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {binOp : PeBinOp} {rev : Bool} {dx dz dout : TensorDims}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    (hPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hVal : validateDagTwoSrc info out0 ws binOp rev dx dz dout xReg zReg taskId = .ok (dst, stages)) :
    let outT : Tensor UInt16 dout := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    RegionValid dst dout ∧
    ∃ st', Machine.stepTwoSrc info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout outT ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTwoSrc at hVal
  obtain ⟨wOp, hOpFind, hVal⟩ := except_bind_ok_dag hVal; have hOpFind := requireSome_ok_dag hOpFind
  obtain ⟨_, hOpVal, hVal⟩ := except_bind_ok_dag hVal; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hcd, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨bcast, hBcastReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨⟨c1, h1, w1⟩, hSrc1Dims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨⟨c2, h2, w2⟩, hSrc2Dims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hc1, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hc1 with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hc2, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hc2 with ⟨rfl, rfl, rfl⟩
  obtain ⟨src1, hDec1, hVal1⟩ := except_bind_ok_dag hVal
  obtain ⟨src2, hDec2, hVal2⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hEq1, hVal3⟩ := except_bind_ok_dag hVal2
  have hEq1 := guardOk_ok_dag hEq1
  obtain ⟨_, hEq2, hVal4⟩ := except_bind_ok_dag hVal3
  have hEq2 := guardOk_ok_dag hEq2
  obtain ⟨dst', hDecDst, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hOutMatch, hVal6⟩ := except_bind_ok_dag hVal5
  have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hDisj1, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨_, hDisj2, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨src1Stage?, hDecSt1, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨src2Stage?, hDecSt2, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨dstStage?, hDecDstSt, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal11
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst dout := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hBufs : ∃ buf1 buf2,
      st.readBuf src1.target = .ok buf1 ∧
      st.readBuf src2.target = .ok buf2 ∧
      ∀ (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w),
        buf1.getD (src1.port.offset
          (Machine.bcastIdx (if rev then dz else dx).c ch.val)
          (Machine.bcastIdx (if rev then dz else dx).h r.val)
          (Machine.bcastIdx (if rev then dz else dx).w col.val) / 2) none =
          some (if rev then tz.bget hbz ch r col else tx.bget hbx ch r col) ∧
        buf2.getD (src2.port.offset
          (Machine.bcastIdx (if rev then dx else dz).c ch.val)
          (Machine.bcastIdx (if rev then dx else dz).h r.val)
          (Machine.bcastIdx (if rev then dx else dz).w col.val) / 2) none =
          some (if rev then tx.bget hbx ch r col else tz.bget hbz ch r col) := by
    cases rev
    · rcases memRegionEquiv_regionMatches hEq1 hxM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hzM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col =>
        ⟨bcast_read_region hbx he1 ch r col, bcast_read_region hbz he2 ch r col⟩⟩
    · rcases memRegionEquiv_regionMatches hEq1 hzM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hxM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col =>
        ⟨bcast_read_region hbz he1 ch r col, bcast_read_region hbx he2 ch r col⟩⟩
  rcases hBufs with ⟨buf1, buf2, hRead1, hRead2, hR12⟩
  have hAllRead : Machine.allCoords dout.c dout.h dout.w (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).isSome &&
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      have ⟨hr1, hr2⟩ := hR12 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hr1, hr2]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).bind fun a =>
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).map fun b =>
        peF16Binary (peBinOpToMachine binOp) a b)
    (fun ch r col => by have ⟨hr1, hr2⟩ := hR12 ch r col; rw [hr1, hr2]; cases rev <;> rfl)
  let stages' := src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent dout.c dout.h dout.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil, List.mem_append] at hr
    have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent dout.c dout.h dout.w)) true ∈
        (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp [l2AccessOfRegion, hL2]
    let hw1 := if rev then dz else dx
    let hw2 := if rev then dx else dz
    let pre := (l2AccessOfRegion src1 hw1.c hw1.h hw1.w false).toList ++
      (src1Stage?.map fun x => L2Access.mk x true).toList ++
      (l2AccessOfRegion src2 hw2.c hw2.h hw2.w false).toList ++
      (src2Stage?.map fun x => L2Access.mk x true).toList
    have hSplit : twoSrcL2Accesses src1 hw1.c hw1.h hw1.w
        src2 hw2.c hw2.h hw2.w dst dout.c dout.h dout.w
        src1Stage? src2Stage? none =
        pre ++ (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp [twoSrcL2Accesses, pre, List.append_assoc]
    rw [hSplit] at hL2Ok
    have hPreMem : L2Access.mk r true ∈ pre := by
      rcases hr with hr1 | hr2
      · cases h1s : src1Stage? with
        | none => simp [h1s] at hr1
        | some s =>
          simp only [h1s, Option.toList_some, List.mem_singleton] at hr1; subst hr1
          simp [pre, h1s]
      · cases h2s : src2Stage? with
        | none => simp [h2s] at hr2
        | some s =>
          simp only [h2s, Option.toList_some, List.mem_singleton] at hr2; subst hr2
          simp [pre, h2s]
    exact checkIntraTaskL2_append hL2Ok hPreMem hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepTwoSrc
    simp only [hOpFind, hOpVal, binaryOp_ofWord_regValue_dag, hKnown, hDims, hTh, hBcastReg,
      hSrc1Dims, hSrc2Dims, hDec1, hDec2, hDecDst, hDisj1, hDisj2, hDecSt1, hDecSt2, hDecDstSt,
      hL2Ok, hRead1, hRead2, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagNeConv_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {effBias? : Option (Array UInt16)}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2)
    (hDwC : isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1))
    (hActV : act.Valid)
    (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl
      isDw weights bias? act srcReg = .ok (dst, stages)) :
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
        readIn weightAt biasAt ch.val r.val col.val)
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro cinW taps readIn weightAt biasAt outT
  unfold validateDagNeConv at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨th, hTh, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hSrc2, hVal6⟩ := except_bind_ok_dag hVal5
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨neComW, hNeComReg, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨kindV, hKindDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨wideV, hWideDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hNcOk, hVal10⟩ := except_bind_ok_dag hVal9
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨fU32, hFDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocgU32, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨fatU32, hFatDec, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨wuU32, hWuDec, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hDwCheck, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨kern, hKern, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hWMatch, hVal18⟩ := except_bind_ok_dag hVal17; have hWMatch := guardOk_ok_dag hWMatch
  obtain ⟨effBias?', hEffReq, hVal18b⟩ := except_bind_ok_dag hVal18
  have hEffReq := requireSome_ok_dag hEffReq
  have hEffEq : effBias?' = effBias? := Option.some.inj (hEffReq.symm.trans hEff)
  subst effBias?'
  obtain ⟨_, hBiasEq, hVal19⟩ := except_bind_ok_dag hVal18b; have hBiasEq := beq_iff_eq.mp (guardOk_ok_dag hBiasEq)
  obtain ⟨_, hActOk, hVal20⟩ := except_bind_ok_dag hVal19
  have hPostEq : ∀ u : UInt16, neConvPostOp kern.relu kern.lut? kern.neScale u = act.eval u := by
    intro u
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | lut actOp =>
      obtain ⟨⟨expTbl, expPreScale, expShift?⟩, hExpCfg, hLutCheck⟩ := except_bind_ok_dag hActOk
      have hExpCfg := requireSome_ok_dag hExpCfg
      have h := guardOk_ok_dag hLutCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, h.2]
      exact lutTable_eval_eq_opPostConv hActV.1 hExpCfg u
  obtain ⟨src, hDecSrc, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hSrcEq, hVal22⟩ := except_bind_ok_dag hVal21
  have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal23⟩ := except_bind_ok_dag hVal22
  obtain ⟨dst', hDecDst, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨_, hOutMatch, hVal25⟩ := except_bind_ok_dag hVal24; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨srcStage?, hDecSrcSt, hVal27⟩ := except_bind_ok_dag hVal26
  obtain ⟨dstStage?, hDecDstSt, hVal28⟩ := except_bind_ok_dag hVal27
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal28
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ convHinReg_le inDims.h kh sy pt outDims.h
  have hWinLe : win ≤ inDims.w := hWinEq ▸ convWinReg_le inDims.w kw sx pl outDims.w
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun o ci tp => kern.weights.getD ((o * cinW + ci) * taps + tp) 0x0000)
          (fun o => kern.bias.getD o 0x0000)
          oc.val oy.val ox.val)) =
      some (outT oc oy ox) := by
    intro oc oy ox
    congr 1
    rw [hPostEq]
    dsimp only [outT]
    congr 1
    apply evalNeConvPixel_congr
    · rw [hBiasEq]
      cases hbi : effBias? with
      | none =>
        simp only [biasAt, hbi]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        split <;> rfl
      | some b => simp [biasAt, hbi]
    · intro ci _ tp _ x
      exact weightsMatch_macProd hWMatch ((oc.val * cinW + ci) * taps + tp) x
    · intro ky hky
      rw [hHinEq]; exact convHinReg_bound_iff hSy oy.isLt hky
    · intro kx hkx
      rw [hWinEq]; exact convWinReg_bound_iff hSx ox.isLt hkx
    · intro ci hci y hy x hx
      have hChLt : (if isDw then oc.val else ci) < inDims.c := by
        cases hdw : isDw with
        | false => simpa [cinW, hdw] using hci
        | true => have ⟨hcc, _, _⟩ := hDwC hdw; simp only [↓reduceIte]; omega
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem _ hChLt y hy x hx]
      simp [readIn, hChLt, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun oc oy ox =>
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun o ci tp => kern.weights.getD ((o * cinW + ci) * taps + tp) 0x0000)
          (fun o => kern.bias.getD o 0x0000)
          oc oy ox)))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeConvResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : neConvL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [neConvL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeConv
    unfold checkDagNeConvDw at hDwCheck
    cases isDw with
    | false =>
      dsimp only [cinW, taps] at hWb
      simp only [Bool.false_eq_true, ↓reduceIte] at hDwCheck hDecDstSt hWb
      have hNoDw := requireNone_ok_dag hDwCheck
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
    | true =>
      dsimp only [cinW, taps] at hWb
      simp only [↓reduceIte] at hDwCheck hDecDstSt hWb
      obtain ⟨wDw, hDwFind, hRest0⟩ := except_bind_ok_dag hDwCheck
      have hDwFind := requireSome_ok_dag hDwFind
      obtain ⟨pgi, hPgiDec, hRest1⟩ := except_bind_ok_dag hRest0
      have hDwCond := guardOk_ok_dag hRest1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hDwCond
      rcases hDwCond with ⟨⟨⟨⟨hPgi1, hCC⟩, hCGt1⟩, hOcg0⟩, hNot1x1⟩
      have hCCb : (inDims.c != outDims.c) = false := by simp [hCC]
      have hOcg0b : (ocgU32.toNat != 0) = false := by simp [hOcg0]
      have hLe1 : decide (inDims.c ≤ 1) = false := by simp; omega
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

private theorem poolBound_iff {dim k s pad outLen o kk : Nat}
    (_hPad : pad < k) (ho : o < outLen) (hkk : kk < k) :
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < ((min dim ((outLen - 1) * s + k - pad) : Nat) : Int)) ↔
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < (dim : Int)) := by
  have hle : o * s ≤ (outLen - 1) * s := Nat.mul_le_mul_right s (by omega)
  by_cases hmin : dim ≤ (outLen - 1) * s + k - pad
  · rw [Nat.min_eq_left hmin]
  · rw [Nat.min_eq_right (by omega)]; omega

private theorem pePoolSumAxis_congr (k : Nat) {f g : Nat → F16Exact}
    (h : ∀ i < k, f i = g i) : pePoolSumAxis k f = pePoolSumAxis k g := by
  unfold pePoolSumAxis
  split
  · exact h 0 (by omega)
  · rw [h 0 (by omega), h 1 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  · rfl

theorem evalPePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalPePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalPePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalPePoolPixel
  cases kind with
  | max =>
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]
  | avg excl =>
    dsimp only
    have hSumEq : pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then F16Exact.ofBits (readIn1 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) =
      pePoolSumAxis kh (fun ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then
          pePoolSumAxis kw fun kx =>
            let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
            if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then F16Exact.ofBits (readIn2 ch iyInt.toNat ixInt.toNat)
            else ⟨false, 0, 0⟩
        else ⟨false, 0, 0⟩) := by
      apply pePoolSumAxis_congr
      intro ky hky
      have hby := hBoundY ky hky
      by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
      · have h2 := hby.mp h1
        simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
        apply pePoolSumAxis_congr
        intro kx hkx
        have hbx := hBoundX kx hkx
        by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
        · have hx2 := hbx.mp hx1
          simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
          rw [hRead _ (by omega) _ (by omega)]
        · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
              ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
          simp only [hx1, hx2, ↓reduceIte]
      · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
        simp only [h1, h2, ↓reduceIte]
    have hCntY : (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin1 : Int) then c + 1 else c) 0 =
      (List.range kh).foldl (fun c ky =>
        let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
        if 0 ≤ iyInt ∧ iyInt < (hin2 : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr
      intro c ky hky
      rw [List.mem_range] at hky
      have hby := hBoundY ky hky
      by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
      · have h2 := hby.mp h1; simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
        simp only [h1, h2, ↓reduceIte]
    have hCntX : (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win1 : Int) then c + 1 else c) 0 =
      (List.range kw).foldl (fun c kx =>
        let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
        if 0 ≤ ixInt ∧ ixInt < (win2 : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr
      intro c kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1; simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    rw [hSumEq, hCntY, hCntX]

theorem evalNePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalNePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalNePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | max =>
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]
  | avg scaleBits =>
    dsimp only
    congr 2
    apply list_foldl_congr
    intro accY ky hky
    rw [List.mem_range] at hky
    have hby := hBoundY ky hky
    by_cases h1 : 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
        ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)
    · have h2 := hby.mp h1
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceIte]
      apply list_foldl_congr
      intro accX kx hkx
      rw [List.mem_range] at hkx
      have hbx := hBoundX kx hkx
      by_cases hx1 : 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have hx2 := hbx.mp hx1
        simp only [hx1.1, hx1.2, hx2.2, and_self, ↓reduceIte]
        rw [hRead _ (by omega) _ (by omega)]
      · have hx2 : ¬(0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)) := fun h => hx1 (hbx.mpr h)
        simp only [hx1, hx2, ↓reduceIte]
    · have h2 : ¬(0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)) := fun h => h1 (hby.mpr h)
      simp only [h1, h2, ↓reduceIte]

theorem validateDagPePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepPePool info ws st = .ok st' ∧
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
  unfold validateDagPePool at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨tgtCfg, hTgtReg, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hTgt0, hVal4⟩ := except_bind_ok_dag hVal3; have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0)
  obtain ⟨peComW, hPeComReg, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨mode, hModeDec, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨_, hModeEq, hVal7⟩ := except_bind_ok_dag hVal6; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal8⟩ := except_bind_ok_dag hVal7; dsimp only at hVal8
  obtain ⟨_, hCfgEq, hVal9⟩ := except_bind_ok_dag hVal8
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨th, hTh, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, hSrc2, hVal11⟩ := except_bind_ok_dag hVal10
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨_, hKindEq, hVal13⟩ := except_bind_ok_dag hVal12
  have hKindEq : dKind = kind := pePoolKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨_, hSrcEq, hVal15⟩ := except_bind_ok_dag hVal14; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨dst', hDecDst, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hOutMatch, hVal18⟩ := except_bind_ok_dag hVal17; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨srcStage?, hDecSrcSt, hVal20⟩ := except_bind_ok_dag hVal19
  obtain ⟨dstStage?, hDecDstSt, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal21
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalPePoolPixel hin win kh kw sy sx pt pl kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        ch.val oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalPePoolPixel_congr
    · intro ky hky; rw [hHinEq]; exact poolBound_iff hPt oy.isLt hky
    · intro kx hkx; rw [hWinEq]; exact poolBound_iff hPl ox.isLt hkx
    · intro y hy x hx
      have hchIn : ch.val < inDims.c := hCC ▸ ch.isLt
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem ch.val hchIn y hy x hx]
      simp [readIn, hchIn, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch oy ox => some (evalPePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepPePool
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hCfg, hTh, hKindDec,
        hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
        bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hCfg, hTh, hv,
        hKindDec, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
        bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagNePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNePool info ws st = .ok st' ∧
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
  unfold validateDagNePool at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨dwW, hDwReg, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨pgi, hPgiDec, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨_, hPgi1, hVal7⟩ := except_bind_ok_dag hVal6; have hPgi1 := beq_iff_eq.mp (guardOk_ok_dag hPgi1)
  obtain ⟨neComW, hNeComReg, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨nKind, hKindDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨wide3x3, hWideDec, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, hNcOk, hVal11⟩ := except_bind_ok_dag hVal10
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocg, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨_, hOcg3, hVal14⟩ := except_bind_ok_dag hVal13; have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  obtain ⟨th, hTh, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hSrc2, hVal16⟩ := except_bind_ok_dag hVal15
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec2, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hKindEq, hVal18⟩ := except_bind_ok_dag hVal17
  have hKindEq : dKind = kind := nePoolKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨_, hSrcEq, hVal20⟩ := except_bind_ok_dag hVal19; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨dst', hDecDst, hVal22⟩ := except_bind_ok_dag hVal21
  obtain ⟨_, hOutMatch, hVal23⟩ := except_bind_ok_dag hVal22; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨srcStage?, hDecSrcSt, hVal25⟩ := except_bind_ok_dag hVal24
  obtain ⟨dstStage?, hDecDstSt, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal26
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalNePoolPixel hin win kh kw sy sx pt pl kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        ch.val oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalNePoolPixel_congr
    · intro ky hky; rw [hHinEq]; exact poolBound_iff hPt oy.isLt hky
    · intro kx hkx; rw [hWinEq]; exact poolBound_iff hPl ox.isLt hkx
    · intro y hy x hx
      have hchIn : ch.val < inDims.c := hCC ▸ ch.isLt
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem ch.val hchIn y hy x hx]
      simp [readIn, hchIn, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch oy ox => some (evalNePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNePool
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hCfg, hDwReg, hPgiDec, hPgi1, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hCfg, hDwReg, hPgiDec, hPgi1, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hv, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

private theorem evalPeReduceCell_congr {sH sD w : Nat} {kind : PeReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ h < sH, ∀ d < sD, ∀ x < w, readIn1 h d x = readIn2 h d x) :
    evalPeReduceCell sH sD w kind readIn1 = evalPeReduceCell sH sD w kind readIn2 := by
  unfold evalPeReduceCell
  split
  · dsimp only
    congr 1
    apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply list_foldl_congr; intro accX x hx; rw [List.mem_range] at hx
    rw [hRead h hh d hd x hx]
  · dsimp only
    apply congrArg (fun acc0 =>
      let acc1 := match kind.scale? with | some sc => peRedMul11 acc0 sc | none => acc0
      let acc2 := match kind.eps? with | some e => peRedAdd24 acc1 e | none => acc1
      evalPeRedPostOp kind.postOp acc2)
    apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply congrArg (peRedAdd24 accD)
    apply congrArg (fun p : F16Exact × F16Exact => peRedAdd24 p.1 p.2)
    apply list_foldl_congr; intro p s _
    have hStrip :
        (List.range 4).foldl (fun sv b =>
          if s * 32 + b * 8 ≥ w then sv
          else
            let bv :=
              let f (lane : Nat) : F16Exact :=
                if s * 32 + b * 8 + lane < w then
                  let v := F16Exact.ofBits (readIn1 h d (s * 32 + b * 8 + lane))
                  if (kind.preOp == 0x1c) = true then { v with neg := false }
                  else if (kind.preOp == 0x01) = true then peRedMul11 v v
                  else v
                else ⟨false, 0, 0⟩
              peRedAdd11 (peRedAdd11 (peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2))
                (peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5))) (peRedAdd11 (f 6) (f 7))
            if (b == 0) = true then bv else peRedAdd11 sv bv) ⟨false, 0, 0⟩ =
        (List.range 4).foldl (fun sv b =>
          if s * 32 + b * 8 ≥ w then sv
          else
            let bv :=
              let f (lane : Nat) : F16Exact :=
                if s * 32 + b * 8 + lane < w then
                  let v := F16Exact.ofBits (readIn2 h d (s * 32 + b * 8 + lane))
                  if (kind.preOp == 0x1c) = true then { v with neg := false }
                  else if (kind.preOp == 0x01) = true then peRedMul11 v v
                  else v
                else ⟨false, 0, 0⟩
              peRedAdd11 (peRedAdd11 (peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2))
                (peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5))) (peRedAdd11 (f 6) (f 7))
            if (b == 0) = true then bv else peRedAdd11 sv bv) ⟨false, 0, 0⟩ := by
      apply list_foldl_congr; intro sv b _
      by_cases hoff : s * 32 + b * 8 ≥ w
      · simp [hoff]
      · simp only [hoff, ↓reduceIte]
        have hLane : ∀ lane,
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (readIn1 h d (s * 32 + b * 8 + lane))
              if (kind.preOp == 0x1c) = true then { v with neg := false }
              else if (kind.preOp == 0x01) = true then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) =
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (readIn2 h d (s * 32 + b * 8 + lane))
              if (kind.preOp == 0x1c) = true then { v with neg := false }
              else if (kind.preOp == 0x01) = true then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) := by
          intro lane
          by_cases hx : s * 32 + b * 8 + lane < w
          · simp only [hx, ↓reduceIte, hRead h hh d hd _ hx]
          · simp [hx]
        simp only [hLane]
    rw [hStrip]

private theorem evalNeChannelReducePixel_congr {cin oy ox : Nat} {kind : NeChannelReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ ch < cin, readIn1 ch oy ox = readIn2 ch oy ox) :
    evalNeChannelReducePixel cin kind readIn1 oy ox =
    evalNeChannelReducePixel cin kind readIn2 oy ox := by
  unfold evalNeChannelReducePixel
  cases kind with
  | max =>
    dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]
  | min =>
    dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]
  | sum scaleBits =>
    dsimp only; congr 2
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]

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

private theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {dst : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok dst) :
    dst.base % 64 = 0 ∧
    (dst.isL2 = true →
      dst.target = .l2 ∧
      (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
    (dst.isL2 = false →
      dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
      (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
      (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨cfgW, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨pVal, _, hOk⟩ := except_bind_ok_dag hOk
  by_cases hp1 : (pVal != 1) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true hp1)] at hOk
    obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
  · rw [ite_eq_right_of_eq_false (h := eq_false hp1)] at hOk
    by_cases hL2 : (mode == portModeL2) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hL2)] at hOk
      obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
      by_cases hb64 : (wBase.toNat % 64 != 0) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hb64)] at hOk
        obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
      · rw [ite_eq_right_of_eq_false (h := eq_false hb64)] at hOk
        have hb64' : wBase.toNat % 64 = 0 := by simpa using hb64
        by_cases hOm : ((ws.find? (·.byteAddr == regResRowStride)).isSome ||
            (ws.find? (·.byteAddr == regResRowBytesA)).isSome) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hOm)] at hOk
          obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · rw [ite_eq_right_of_eq_false (h := eq_false hOm)] at hOk
          have hFinishL2 : ∀ cStr nStr,
              ((sC > 1 → cStr = 16) ∧ (sC ≤ 1 → cStr = 0)) →
              ((sN > 1 → nStr = sC * 16) ∧ (sN ≤ 1 → nStr = 0)) →
              (have port : PeRedDstPort := { target := .l2, base := wBase.toNat, nStride := nStr, cStride := cStr, isL2 := true };
               have ext := port.extent sN sC;
               have __do_jp := fun (_ : Unit) => pure (f := Except String) port;
               if wBase.toNat + ext > l2CapacityBytes then
                 (do .error s!"PE reduce result port: L2 range [{wBase.toNat}, {wBase.toNat + ext}) exceeds L2 capacity {l2CapacityBytes}"; __do_jp ())
               else __do_jp ()) = .ok dst →
              dst.base % 64 = 0 ∧
              (dst.isL2 = true →
                dst.target = .l2 ∧
                (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
              (dst.isL2 = false →
                dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
            intro cStr nStr hCProps hNProps hRest
            by_cases hCap : wBase.toNat + (PeRedDstPort.mk .l2 wBase.toNat nStr cStr true).extent sN sC > l2CapacityBytes
            · rw [ite_eq_left_of_eq_true (h := eq_true hCap)] at hRest
              obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
            · rw [ite_eq_right_of_eq_false (h := eq_false hCap)] at hRest
              simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
              exact ⟨hb64', fun _ => ⟨rfl, hCProps.1, hCProps.2, hNProps.1, hNProps.2⟩, fun hc => by cases hc⟩
          have hAfterCL2 : ∀ cStr,
              ((sC > 1 → cStr = 16) ∧ (sC ≤ 1 → cStr = 0)) →
              (have __do_jp := fun nStride =>
                have port : PeRedDstPort := { target := .l2, base := wBase.toNat, nStride := nStride, cStride := cStr, isL2 := true };
                have ext := port.extent sN sC;
                have __do_jp := fun (_ : Unit) => pure (f := Except String) port;
                if wBase.toNat + ext > l2CapacityBytes then
                  (do .error s!"PE reduce result port: L2 range [{wBase.toNat}, {wBase.toNat + ext}) exceeds L2 capacity {l2CapacityBytes}"; __do_jp ())
                else __do_jp ();
               if sN > 1 then do
                 let sv := (← reg ws regResRowBytesB "resRowBytesB").toNat
                 if sv != sC * 16 then .error s!"PE reduce result port: L2 resRowBytesB {sv} != expected {sC * 16}"
                 else __do_jp sv
               else if (ws.find? (·.byteAddr == regResRowBytesB)).isSome then
                 .error "PE reduce result port: L2 mode with sN=1 must omit resRowBytesB"
               else __do_jp 0) = .ok dst →
              dst.base % 64 = 0 ∧
              (dst.isL2 = true →
                dst.target = .l2 ∧
                (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
              (dst.isL2 = false →
                dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
            intro cStr hCProps hN
            by_cases hsn : sN > 1
            · rw [ite_eq_left_of_eq_true (h := eq_true hsn)] at hN
              obtain ⟨wN, _, hN⟩ := except_bind_ok_dag hN
              by_cases hne : (wN.toNat != sC * 16) = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hne)] at hN; cases hN
              · rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hN
                exact hFinishL2 cStr wN.toNat hCProps ⟨fun _ => by simpa using hne, fun hle => by omega⟩ hN
            · rw [ite_eq_right_of_eq_false (h := eq_false hsn)] at hN
              by_cases hpre : (ws.find? (·.byteAddr == regResRowBytesB)).isSome = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hN; cases hN
              · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hN
                exact hFinishL2 cStr 0 hCProps ⟨fun hgt => by omega, fun _ => rfl⟩ hN
          by_cases hsc : sC > 1
          · rw [ite_eq_left_of_eq_true (h := eq_true hsc)] at hOk
            obtain ⟨wC, _, hOk⟩ := except_bind_ok_dag hOk
            by_cases hne : (wC.toNat != 16) = true
            · rw [ite_eq_left_of_eq_true (h := eq_true hne)] at hOk; cases hOk
            · rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hOk
              exact hAfterCL2 wC.toNat ⟨fun _ => by simpa using hne, fun hle => by omega⟩ hOk
          · rw [ite_eq_right_of_eq_false (h := eq_false hsc)] at hOk
            by_cases hpre : (ws.find? (·.byteAddr == regResChanStride)).isSome = true
            · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hOk; cases hOk
            · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hOk
              exact hAfterCL2 0 ⟨fun hgt => by omega, fun _ => rfl⟩ hOk
    · rw [ite_eq_right_of_eq_false (h := eq_false hL2)] at hOk
      by_cases hDma : (mode == portModeDma) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hDma)] at hOk
        obtain ⟨dirVal, _, hOk⟩ := except_bind_ok_dag hOk
        by_cases hdir : (dirVal != 1) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hdir)] at hOk
          obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · rw [ite_eq_right_of_eq_false (h := eq_false hdir)] at hOk
          obtain ⟨fmtVal, _, hOk⟩ := except_bind_ok_dag hOk
          by_cases hfmt : (fmtVal != resFmtWordP1) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hfmt)] at hOk
            obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
          · rw [ite_eq_right_of_eq_false (h := eq_false hfmt)] at hOk
            cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
            | none => rw [hLo] at hOk; cases hOk
            | some wLo =>
              rw [hLo] at hOk; dsimp only at hOk
              cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
              | none => rw [hHi] at hOk; cases hOk
              | some wHi =>
                rw [hHi] at hOk; dsimp only at hOk
                cases hSlot : wLo.barSlot with
                | none => rw [hSlot] at hOk; cases hOk
                | some slot =>
                  rw [hSlot] at hOk; dsimp only at hOk
                  by_cases hSlm : (wHi.barSlot != some slot) = true
                  · rw [ite_eq_left_of_eq_true (h := eq_true hSlm)] at hOk
                    obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · rw [ite_eq_right_of_eq_false (h := eq_false hSlm)] at hOk
                    by_cases hb64 : (((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 != 0) = true
                    · rw [ite_eq_left_of_eq_true (h := eq_true hb64)] at hOk
                      obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · rw [ite_eq_right_of_eq_false (h := eq_false hb64)] at hOk
                      have hb64' : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := by simpa using hb64
                      by_cases hOm : (ws.find? (·.byteAddr == regResDmaRowStride)).isSome = true
                      · rw [ite_eq_left_of_eq_true (h := eq_true hOm)] at hOk
                        obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · rw [ite_eq_right_of_eq_false (h := eq_false hOm)] at hOk
                        have hFinishDma : ∀ cStr nStr,
                            ((sC > 1 → 64 ≤ cStr ∧ cStr % 64 = 0) ∧ (sC ≤ 1 → cStr = 0)) →
                            ((sN > 1 → 64 ≤ nStr ∧ nStr % 64 = 0) ∧ (sN ≤ 1 → nStr = 0)) →
                            (have __do_jp := fun (_ : Unit) =>
                              let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
                              let port : PeRedDstPort := { target := .l2, base := base, nStride := nStr, cStride := cStr, isL2 := false }
                              let ext := port.extent sN sC
                              resolveBarTarget info slot >>= fun bt =>
                                match bt with
                                | .surface s =>
                                  have __do_jp := fun (_ : Unit) =>
                                    have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .outputSurf s.sect.addr s.span.toNat }
                                    if base + ext > min s.span.toNat s.sect.size.toNat then
                                      (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"; __do_jp ())
                                    else __do_jp ()
                                  if s.direction != .output then
                                    (do unsupported "PE reduce result port bound to a non-output surface"; __do_jp ())
                                  else __do_jp ()
                                | .scratch sc =>
                                  have __do_jp := fun (_ : Unit) =>
                                    have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .scratch sc.size.toNat }
                                    if base + ext > sc.size.toNat then
                                      (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"; __do_jp ())
                                    else __do_jp ()
                                  if slot != barSlotScratch then
                                    (do .error s!"PE reduce result port: scratch BAR slot {slot} != {barSlotScratch}"; __do_jp ())
                                  else __do_jp ()
                                | .kernel _ => unsupported "PE reduce result port bound to the kernel section"
                                | .configZero => .error s!"PE reduce result port: BAR slot {slot} has zero base"
                             if (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStr) || decide (nStr ≥ sC * cStr))) = true then
                               (do .error s!"PE reduce result port: overlapping DMA output strides (cStride={cStr}, nStride={nStr}) for {sN}x{sC}"; __do_jp ())
                             else __do_jp ()) = .ok dst →
                            dst.base % 64 = 0 ∧
                            (dst.isL2 = true →
                              dst.target = .l2 ∧
                              (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
                            (dst.isL2 = false →
                              dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                              (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                              (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
                          intro cStr nStr hCProps hNProps hRest
                          by_cases hNoOvl : (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStr) || decide (nStr ≥ sC * cStr))) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hNoOvl)] at hRest
                            obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                          · rw [ite_eq_right_of_eq_false (h := eq_false hNoOvl)] at hRest
                            have hOvl : sC > 1 → sN > 1 → cStr ≥ sN * nStr ∨ nStr ≥ sC * cStr := by
                              intro hc hn
                              simp only [hc, hn, decide_true, Bool.true_and, Bool.not_eq_true',
                                Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, Nat.not_le] at hNoOvl
                              by_cases h1 : cStr ≥ sN * nStr
                              · exact Or.inl h1
                              · right
                                have hlt1 : cStr < sN * nStr := Nat.lt_of_not_ge h1
                                exact Nat.le_of_not_lt fun h2 => hNoOvl hlt1 h2
                            obtain ⟨bt, _, hRest⟩ := except_bind_ok_dag hRest
                            cases bt with
                            | surface s =>
                              dsimp only at hRest
                              by_cases hdirS : (s.direction != .output) = true
                              · rw [ite_eq_left_of_eq_true (h := eq_true hdirS)] at hRest
                                obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                              · rw [ite_eq_right_of_eq_false (h := eq_false hdirS)] at hRest
                                by_cases hOob : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) +
                                    (PeRedDstPort.mk .l2 ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) nStr cStr false).extent sN sC >
                                    min s.span.toNat s.sect.size.toNat
                                · rw [ite_eq_left_of_eq_true (h := eq_true hOob)] at hRest
                                  obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                                · rw [ite_eq_right_of_eq_false (h := eq_false hOob)] at hRest
                                  simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
                                  exact ⟨hb64', fun hc => by simp at hc,
                                    fun _ => ⟨by simp, fun _ _ => by simp, hCProps.1, hCProps.2, hNProps.1, hNProps.2, hOvl⟩⟩
                            | scratch sc =>
                              dsimp only at hRest
                              by_cases hSlt : (slot != barSlotScratch) = true
                              · rw [ite_eq_left_of_eq_true (h := eq_true hSlt)] at hRest
                                obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                              · rw [ite_eq_right_of_eq_false (h := eq_false hSlt)] at hRest
                                by_cases hOob : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) +
                                    (PeRedDstPort.mk .l2 ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) nStr cStr false).extent sN sC >
                                    sc.size.toNat
                                · rw [ite_eq_left_of_eq_true (h := eq_true hOob)] at hRest
                                  obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                                · rw [ite_eq_right_of_eq_false (h := eq_false hOob)] at hRest
                                  simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
                                  exact ⟨hb64', fun hc => by simp at hc,
                                    fun _ => ⟨by simp, fun _ _ => by simp, hCProps.1, hCProps.2, hNProps.1, hNProps.2, hOvl⟩⟩
                            | kernel _ => cases hRest
                            | configZero => cases hRest
                        have hAfterCDma : ∀ cStr,
                            ((sC > 1 → 64 ≤ cStr ∧ cStr % 64 = 0) ∧ (sC ≤ 1 → cStr = 0)) →
                            (have __do_jp := fun nStride =>
                              have __do_jp := fun (_ : Unit) =>
                                let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
                                let port : PeRedDstPort := { target := .l2, base := base, nStride := nStride, cStride := cStr, isL2 := false }
                                let ext := port.extent sN sC
                                resolveBarTarget info slot >>= fun bt =>
                                  match bt with
                                  | .surface s =>
                                    have __do_jp := fun (_ : Unit) =>
                                      have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .outputSurf s.sect.addr s.span.toNat }
                                      if base + ext > min s.span.toNat s.sect.size.toNat then
                                        (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"; __do_jp ())
                                      else __do_jp ()
                                    if s.direction != .output then
                                      (do unsupported "PE reduce result port bound to a non-output surface"; __do_jp ())
                                    else __do_jp ()
                                  | .scratch sc =>
                                    have __do_jp := fun (_ : Unit) =>
                                      have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .scratch sc.size.toNat }
                                      if base + ext > sc.size.toNat then
                                        (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"; __do_jp ())
                                      else __do_jp ()
                                    if slot != barSlotScratch then
                                      (do .error s!"PE reduce result port: scratch BAR slot {slot} != {barSlotScratch}"; __do_jp ())
                                    else __do_jp ()
                                  | .kernel _ => unsupported "PE reduce result port bound to the kernel section"
                                  | .configZero => .error s!"PE reduce result port: BAR slot {slot} has zero base"
                              if (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStride) || decide (nStride ≥ sC * cStr))) = true then
                                (do .error s!"PE reduce result port: overlapping DMA output strides (cStride={cStr}, nStride={nStride}) for {sN}x{sC}"; __do_jp ())
                              else __do_jp ();
                             if sN > 1 then do
                               let sv := (← reg ws regResDmaNStride "resDmaNStride").toNat
                               if sv < 64 || sv % 64 != 0 then
                                 .error s!"PE reduce result port: DMA resDmaNStride ({sv}) must be >= 64 and 64-byte aligned"
                               else __do_jp sv
                             else if (ws.find? (·.byteAddr == regResDmaNStride)).isSome then
                               .error "PE reduce result port: DMA mode with sN=1 must omit resDmaNStride"
                             else __do_jp 0) = .ok dst →
                            dst.base % 64 = 0 ∧
                            (dst.isL2 = true →
                              dst.target = .l2 ∧
                              (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
                            (dst.isL2 = false →
                              dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                              (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                              (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
                          intro cStr hCProps hN
                          by_cases hsn : sN > 1
                          · rw [ite_eq_left_of_eq_true (h := eq_true hsn)] at hN
                            obtain ⟨wN, _, hN⟩ := except_bind_ok_dag hN
                            by_cases hbad : (decide (wN.toNat < 64) || wN.toNat % 64 != 0) = true
                            · rw [ite_eq_left_of_eq_true (h := eq_true hbad)] at hN; cases hN
                            · rw [ite_eq_right_of_eq_false (h := eq_false hbad)] at hN
                              simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
                              exact hFinishDma cStr wN.toNat hCProps ⟨fun _ => ⟨hbad.1, by omega⟩, fun hle => by omega⟩ hN
                          · rw [ite_eq_right_of_eq_false (h := eq_false hsn)] at hN
                            by_cases hpre : (ws.find? (·.byteAddr == regResDmaNStride)).isSome = true
                            · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hN; cases hN
                            · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hN
                              exact hFinishDma cStr 0 hCProps ⟨fun hgt => by omega, fun _ => rfl⟩ hN
                        by_cases hsc : sC > 1
                        · rw [ite_eq_left_of_eq_true (h := eq_true hsc)] at hOk
                          obtain ⟨wC, _, hOk⟩ := except_bind_ok_dag hOk
                          by_cases hbad : (decide (wC.toNat < 64) || wC.toNat % 64 != 0) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hbad)] at hOk; cases hOk
                          · rw [ite_eq_right_of_eq_false (h := eq_false hbad)] at hOk
                            simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
                            exact hAfterCDma wC.toNat ⟨fun _ => ⟨hbad.1, by omega⟩, fun hle => by omega⟩ hOk
                        · rw [ite_eq_right_of_eq_false (h := eq_false hsc)] at hOk
                          by_cases hpre : (ws.find? (·.byteAddr == regResDmaPlaneStride)).isSome = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hOk; cases hOk
                          · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hOk
                            exact hAfterCDma 0 ⟨fun hgt => by omega, fun _ => rfl⟩ hOk
      · rw [ite_eq_right_of_eq_false (h := eq_false hDma)] at hOk; cases hOk

private theorem peRedDstPort_coordOf_offset {p : PeRedDstPort} {sN sC n c : Nat}
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0) ∧
      (sC > 1 → sN > 1 → p.cStride ≥ sN * p.nStride ∨ p.nStride ≥ sC * p.cStride))
    (hn : n < sN) (hc : c < sC) :
    p.coordOf sN sC (p.offset n c) = some (n, c) := by
  unfold PeRedDstPort.coordOf PeRedDstPort.offset
  have hge : ¬(p.base + n * p.nStride + c * p.cStride < p.base) := by omega
  have hsub : p.base + n * p.nStride + c * p.cStride - p.base = n * p.nStride + c * p.cStride := by omega
  simp only [hge, ↓reduceIte, hsub]
  by_cases hn1 : sN = 1
  · have hn0 : n = 0 := by omega
    subst hn1 hn0
    by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0; simp
    · simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false, ↓reduceIte,
        Nat.zero_mul, Nat.zero_add]
      have hcsPos : 0 < p.cStride := by
        cases hli : p.isL2
        · have := (hDma hli).1 (by omega); omega
        · have := (hL2 hli).1 (by omega); omega
      rw [Nat.mul_div_cancel _ hcsPos, Nat.mul_mod_left]
      simp [hc]
  · by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0
      simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and, ↓reduceIte,
        Nat.zero_mul, Nat.add_zero]
      have hnsPos : 0 < p.nStride := by
        cases hli : p.isL2
        · have := (hDma hli).2.2.1 (by omega); omega
        · have := (hL2 hli).2.2.1 (by omega); omega
      rw [Nat.mul_div_cancel _ hnsPos, Nat.mul_mod_left]
      simp [hn]
    · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hnsPos : 0 < p.nStride := by
        cases hli : p.isL2
        · have := (hDma hli).2.2.1 (by omega); omega
        · have := (hL2 hli).2.2.1 (by omega); omega
      have hcsPos : 0 < p.cStride := by
        cases hli : p.isL2
        · have := (hDma hli).1 (by omega); omega
        · have := (hL2 hli).1 (by omega); omega
      by_cases hMajor : p.cStride ≥ sN * p.nStride
      · simp only [hMajor, ↓reduceIte]
        have hnLt : n * p.nStride < p.cStride := by
          have h1 : (n + 1) * p.nStride ≤ sN * p.nStride := Nat.mul_le_mul_right _ hn
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hComm : n * p.nStride + c * p.cStride = c * p.cStride + n * p.nStride := by omega
        rw [hComm]
        have ⟨hd1, hm1⟩ := div_mod_linear (a := c) hnLt
        rw [hd1, hm1, Nat.mul_div_cancel _ hnsPos, Nat.mul_mod_left]
        simp [hn, hc]
      · simp only [hMajor, ↓reduceIte]
        have hOther : p.nStride ≥ sC * p.cStride := by
          cases hli : p.isL2
          · rcases (hDma hli).2.2.2.2 (by omega) (by omega) with h1 | h2
            · exact absurd h1 hMajor
            · exact h2
          · have h1 := (hL2 hli).1 (by omega)
            have h2 := (hL2 hli).2.2.1 (by omega)
            rw [h1, h2]; exact Nat.le_refl _
        have hcLt : c * p.cStride < p.nStride := by
          have h1 : (c + 1) * p.cStride ≤ sC * p.cStride := Nat.mul_le_mul_right _ hc
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have ⟨hd1, hm1⟩ := div_mod_linear (a := n) hcLt
        rw [hd1, hm1, Nat.mul_div_cancel _ hcsPos, Nat.mul_mod_left]
        simp [hn, hc]

private theorem peRedDstPort_disjoint_outside {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none ∧ p.inWrittenRow sN sC b = false := by
  rcases hDisj with hlt | hge
  · exact ⟨by unfold PeRedDstPort.coordOf; simp [hlt], by unfold PeRedDstPort.inWrittenRow; simp [hlt]⟩
  · have hNotLt : ¬(b < p.base) := by omega
    have hExtBnd : ∀ n c rem, n < sN → c < sC → rem < (if p.isL2 then 16 else 64) →
        n * p.nStride + c * p.cStride + rem < p.extent sN sC := by
      intro n c rem hn hc hrem
      unfold PeRedDstPort.extent
      cases hli : p.isL2
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
        have h1 : n * p.nStride ≤ (sN - 1) * p.nStride := Nat.mul_le_mul_right _ (by omega)
        have h2 : c * p.cStride ≤ (sC - 1) * p.cStride := Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [hli, ↓reduceIte] at hrem ⊢
        have hge64 := alignUp64_ge (sN * sC * 16)
        have hcStr : c * p.cStride = c * 16 := by
          by_cases h1 : sC > 1
          · rw [(hL2 hli).1 h1]
          · have : c = 0 := by omega
            subst this; simp
        have hnStr : n * p.nStride = n * (sC * 16) := by
          by_cases h1 : sN > 1
          · rw [(hL2 hli).2.2.1 h1]
          · have : n = 0 := by omega
            subst this; simp
        rw [hcStr, hnStr]
        have h1 : c * 16 + rem < (c + 1) * 16 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (c + 1) * 16 ≤ sC * 16 := Nat.mul_le_mul_right _ hc
        have h3 : n * (sC * 16) + (c * 16 + rem) < (n + 1) * (sC * 16) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : (n + 1) * (sC * 16) ≤ sN * (sC * 16) := Nat.mul_le_mul_right _ hn
        have h5 : sN * (sC * 16) = sN * sC * 16 := by rw [Nat.mul_assoc]
        omega
    have hLinePos : 0 < (if p.isL2 then 16 else 64) := by cases p.isL2 <;> decide
    constructor
    · unfold PeRedDstPort.coordOf
      simp only [hNotLt, ↓reduceIte]
      by_cases hn1 : sN = 1
      · by_cases hc1 : sC = 1
        · subst hn1 hc1
          have h0 := hExtBnd 0 0 0 (by omega) (by omega) hLinePos
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hne : (b == p.base) = false := by simp; omega
          simp [hne]
        · subst hn1
          simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (decide ((b - p.base) / p.cStride < sC) && (b - p.base) % p.cStride == 0) = true
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            have hdm := Nat.div_add_mod (b - p.base) p.cStride
            rw [Nat.mul_comm p.cStride, hcond.2, Nat.add_zero] at hdm
            have hlt := hExtBnd 0 ((b - p.base) / p.cStride) 0 (by omega) hcond.1 hLinePos
            omega
          · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
      · by_cases hc1 : sC = 1
        · subst hc1
          simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (decide ((b - p.base) / p.nStride < sN) && (b - p.base) % p.nStride == 0) = true
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm p.nStride, hcond.2, Nat.add_zero] at hdm
            have hlt := hExtBnd ((b - p.base) / p.nStride) 0 0 hcond.1 (by omega) hLinePos
            omega
          · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
        · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hMaj : p.cStride ≥ sN * p.nStride
          · simp only [hMaj, ↓reduceIte]
            by_cases hcond : (decide ((b - p.base) % p.cStride / p.nStride < sN) &&
                decide ((b - p.base) / p.cStride < sC) && (b - p.base) % p.cStride % p.nStride == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
              rw [Nat.mul_comm p.cStride] at hdm1
              rw [Nat.mul_comm p.nStride, hcond.2, Nat.add_zero] at hdm2
              have hlt := hExtBnd (((b - p.base) % p.cStride) / p.nStride) ((b - p.base) / p.cStride) 0
                hcond.1.1 hcond.1.2 hLinePos
              omega
            · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
          · simp only [hMaj, ↓reduceIte]
            by_cases hcond : (decide ((b - p.base) / p.nStride < sN) &&
                decide ((b - p.base) % p.nStride / p.cStride < sC) && (b - p.base) % p.nStride % p.cStride == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
              rw [Nat.mul_comm p.nStride] at hdm1
              rw [Nat.mul_comm p.cStride, hcond.2, Nat.add_zero] at hdm2
              have hlt := hExtBnd ((b - p.base) / p.nStride) (((b - p.base) % p.nStride) / p.cStride) 0
                hcond.1.1 hcond.1.2 hLinePos
              omega
            · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
    · unfold PeRedDstPort.inWrittenRow
      simp only [hNotLt, ↓reduceIte]
      by_cases hn1 : sN = 1
      · by_cases hc1 : sC = 1
        · subst hn1 hc1
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_false_iff_not, Nat.not_lt]
          have hExtGe : (if p.isL2 then 16 else 64) ≤ p.extent 1 1 := by
            unfold PeRedDstPort.extent; cases p.isL2
            · simp
            · simp only [↓reduceIte, Nat.one_mul]; exact alignUp64_ge 16
          omega
        · subst hn1
          simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
          by_cases hltC : (b - p.base) / p.cStride < sC
          · right
            refine Nat.le_of_not_lt fun hltR => ?_
            have hdm := Nat.div_add_mod (b - p.base) p.cStride
            rw [Nat.mul_comm p.cStride] at hdm
            have hlt := hExtBnd 0 ((b - p.base) / p.cStride) ((b - p.base) % p.cStride) (by omega) hltC hltR
            omega
          · exact Or.inl (by omega)
      · by_cases hc1 : sC = 1
        · subst hc1
          simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
          by_cases hltN : (b - p.base) / p.nStride < sN
          · right
            refine Nat.le_of_not_lt fun hltR => ?_
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm p.nStride] at hdm
            have hlt := hExtBnd ((b - p.base) / p.nStride) 0 ((b - p.base) % p.nStride) hltN (by omega) hltR
            omega
          · exact Or.inl (by omega)
        · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hli : p.isL2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hMaj : p.cStride ≥ sN * p.nStride
            · simp only [hMaj, ↓reduceIte]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
              by_cases hnc : ((b - p.base) % p.cStride) / p.nStride < sN ∧ (b - p.base) / p.cStride < sC
              · right; refine Nat.le_of_not_lt fun hltR => ?_
                have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
                rw [Nat.mul_comm p.cStride] at hdm1; rw [Nat.mul_comm p.nStride] at hdm2
                have hlt := hExtBnd (((b - p.base) % p.cStride) / p.nStride) ((b - p.base) / p.cStride)
                  (((b - p.base) % p.cStride) % p.nStride) hnc.1 hnc.2 (by simpa [hli] using hltR)
                omega
              · left; by_cases h1 : ((b - p.base) % p.cStride) / p.nStride < sN
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
            · simp only [hMaj, ↓reduceIte]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
              by_cases hnc : (b - p.base) / p.nStride < sN ∧ ((b - p.base) % p.nStride) / p.cStride < sC
              · right; refine Nat.le_of_not_lt fun hltR => ?_
                have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
                rw [Nat.mul_comm p.nStride] at hdm1; rw [Nat.mul_comm p.cStride] at hdm2
                have hlt := hExtBnd ((b - p.base) / p.nStride) (((b - p.base) % p.nStride) / p.cStride)
                  (((b - p.base) % p.nStride) % p.cStride) hnc.1 hnc.2 (by simpa [hli] using hltR)
                omega
              · left; by_cases h1 : (b - p.base) / p.nStride < sN
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
          · simp only [↓reduceIte, decide_eq_false_iff_not, Nat.not_lt]
            exact hge

private theorem read_writePeRedDstRegion_disjoint (buf : Surface UInt16) {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0))
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD (b / 2) none = buf.getD (b / 2) none := by
  have ⟨hCoord, hRow⟩ := peRedDstPort_disjoint_outside hsN hsC hL2 hDma hDisj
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
  · by_cases h2 : base + oc * oh * 64 ≤ b
    · exact Or.inr h2
    · exfalso
      have hIn : base ≤ b ∧ b < base + oc * oh * 64 := ⟨Nat.le_of_not_lt h1, Nat.lt_of_not_le h2⟩
      unfold MemPort.inWrittenRow at hRow
      simp only [show (b < base || b ≥ base + oc * oh * 64) = false by
        simp [Bool.or_eq_false_iff]; omega, Bool.false_eq_true, ↓reduceIte] at hRow
      have hMod64 : ((b - base) % (oh * 64)) % 64 < alignUp (2 * 1) 64 := by
        have : alignUp (2 * 1) 64 = 64 := by decide
        rw [this]; exact Nat.mod_lt _ (by omega)
      have hOhPos : 0 < oh := by
        by_cases h0 : oh = 0
        · subst h0; simp at hIn; omega
        · omega
      have hY : ((b - base) % (oh * 64)) / 64 < oh :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
      have hCh : (b - base) / (oh * 64) < oc :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc]; omega)
      simp [hCh, hY] at hRow
      have hA64 : alignUp 2 64 = 64 := by decide
      omega

set_option maxHeartbeats 800000 in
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
  obtain ⟨_, hDimsEq, hVal⟩ := except_bind_ok_dag hVal
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨⟨⟨hsN, hsC⟩, hsH⟩, hsD⟩, hwEq⟩, hOutC⟩, hOutH⟩, hOutW⟩
  subst hwEq
  obtain ⟨tgtCfg, hTgtReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hTgt0, hVal⟩ := except_bind_ok_dag hVal; have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0)
  obtain ⟨peComW, hPeComReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨mode, hModeDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hModeEq, hVal⟩ := except_bind_ok_dag hVal; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨⟨⟩, hPeTile, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec, hValK⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hKindEq, hValS⟩ := except_bind_ok_dag hValK
  have hKindEq : dKind = kind := peReduceKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal⟩ := except_bind_ok_dag hValS
  obtain ⟨_, hSrcMatch, hVal⟩ := except_bind_ok_dag hVal; have hSrcMatch := guardOk_ok_dag hSrcMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
  rcases hSrcMatch with ⟨⟨⟨⟨⟨⟨hSrcTgt, hSrcBase⟩, _⟩, hSrcN⟩, hSrcC⟩, hSrcH⟩, hSrcD⟩
  have hSrcTgtEq : src.target = srcReg.target := memTarget_eq_of_beq hSrcTgt
  obtain ⟨dst, hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOutMatch, hVal⟩ := except_bind_ok_dag hVal; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨dstReg0, hDstRegMake, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOvlGuard, hVal⟩ := except_bind_ok_dag hVal; have hOvlGuard := guardOk_ok_dag hOvlGuard
  obtain ⟨srcStage?, hDecSrcSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dstStage?, hDecDstSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨hDstRegEq, rfl⟩
  subst dstReg0
  have hDstProps := decodePeRedDstPort_props hDecDst
  obtain ⟨hBase64, hDstL2P, hDstDmaP⟩ := hDstProps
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
  have hNoSameOvl : memTargetsAlias src.target dst.target = true →
      dst.base + dst.extent sN sC ≤ src.base ∨ src.base + src.extent sN sC sH sD inDims.w ≤ dst.base := by
    intro hAl
    simp only [hAl, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hOvlGuard
    exact hOvlGuard
  -- Dimensions and canonical 3D region validity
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
      unfold memPortStridesOk; dsimp only
      rw [hSurfRow1, hSurfPlane1, hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
    · rw [hDstRegInfo.2.2.1 hli]
      unfold memPortStridesOk; dsimp only
      rw [hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
  have hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64 := by
    have hSum : (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) + 64 = outDims.c * outDims.h * 64 := by
      cases hc : outDims.c with
      | zero => have := hOutPos.1; omega
      | succ c' =>
        cases hh : outDims.h with
        | zero => have := hOutPos.2.1; omega
        | succ h' =>
          simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add]; omega
    have hGe : 2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) ≤ outDims.c * outDims.h * 64 := by omega
    have hDvd : (outDims.c * outDims.h * 64) % 64 = 0 := by omega
    have hLe := alignUp64_le_of_le_dvd hGe hDvd
    have hGe2 := alignUp64_ge (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    have hDvd2 := alignUp64_dvd (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    omega
  have hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w := by
    cases hli : dst.isL2
    · rw [(hDstRegInfo.2.2.2 hli).2.2]
      have ⟨hCStr, hNStr, _⟩ := hDstRegInfo.2.2.2 hli
      unfold PeRedDstPort.extent MemPort.extent
      simp only [hli, Bool.false_eq_true, ↓reduceIte, hOutW, hSurfRow1, hSurfPlane1]
      rw [hChwExt]
      rw [hsC] at hCStr; rw [hsN] at hNStr; rw [hsN, hsC, hOutC, hOutH]
      cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutDmaStride, hSurfRow1, hSurfPlane1] at hCStr hNStr ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hCStr ⊢
          rcases hCStr with hh1 | hEq
          · rw [hh1]; simp
          · rw [hEq]; cases hh : inDims.h with | zero => omega | succ h' => simp [Nat.succ_mul]
        · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hCStr hNStr ⊢
          have hCEq : dst.cStride = inDims.h * 64 := by
            rcases hCStr with h | h
            · exact absurd h hc1
            · rw [h, hOutH]; simp [peReduceAxes, show (inDims.c == 1) = false by simp [hc1]]
          rw [hCEq]
          rcases hNStr with hh1 | hNEq
          · rw [hh1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
            cases hc : inDims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
          · rw [hNEq]
            cases hc : inDims.c with
            | zero => omega
            | succ c' =>
              cases hh : inDims.h with
              | zero => omega
              | succ h' => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add]; omega
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one] at hCStr ⊢
        rcases hCStr with hc1 | hEq
        · rw [hc1]; simp
        · rw [hEq, hOutH]; simp only [peReduceAxes, Nat.one_mul]
          cases hc : inDims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hCStr ⊢
        rcases hCStr with hh1 | hEq
        · rw [hh1]; simp
        · rw [hEq]; cases hh : inDims.h with | zero => omega | succ h' => simp [Nat.succ_mul]
      · split <;> simp
    · rw [hDstRegInfo.2.2.1 hli]
      unfold PeRedDstPort.extent MemPort.extent
      simp only [hli, ↓reduceIte]
      have hProd : sN * sC = outDims.h * outDims.c := by
        rw [hsN, hsC, hOutC, hOutH]; unfold peReduceAxes
        cases rc with
        | false =>
          cases rh with
          | false => by_cases hc1 : inDims.c = 1 <;> simp [hc1]
          | true => simp
        | true =>
          cases rh with
          | false => simp [Nat.mul_comm]
          | true => by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
      rw [← Nat.mul_assoc, hProd, Nat.mul_assoc]
  -- Source element agreement across all 5 cases of `peReduceAxes`
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgtEq]; exact hReadSrc0
  have hSrcOffset : ∀ n < sN, ∀ c < sC, ∀ h < sH, ∀ d < sD, ∀ x < inDims.w,
      let (lC, lH) := peRedHwToIn inDims.c inDims.h rc rh n c h d
      lC < inDims.c ∧ lH < inDims.h ∧ src.offset n c h d x = srcReg.port.offset lC lH x := by
    intro n hn c hc h hh d hd x hx
    have hPortOff : ∀ lC lH, srcReg.port.offset lC lH x =
        srcReg.port.base + lC * srcReg.port.chanStride + lH * srcReg.port.rowStride + 2 * x := by
      intro lC lH; unfold MemPort.offset; cases srcReg.port.layout <;> dsimp only <;> omega
    rw [hsN] at hn hSrcN; rw [hsC] at hc hSrcC; rw [hsH] at hh hSrcH; rw [hsD] at hd hSrcD
    cases rc <;> cases rh <;> simp only [peReduceAxes, peRedHwToIn, PeRedSrcPort.offset, peRedAxisStride] at hn hc hh hd hSrcN hSrcC hSrcH hSrcD ⊢
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hn hc hh hd hSrcC ⊢
        have hn0 : n = 0 := by omega
        have hh0 : h = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hn0 hh0 hd0
        refine ⟨by omega, hc, ?_⟩
        rw [hPortOff, hSrcBase]
        rcases hSrcC with h1 | hEq
        · have hc0 : c = 0 := by omega
          subst hc0; simp
        · rw [hEq]; simp
      · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hn hc hh hd hSrcN hSrcC ⊢
        have hh0 : h = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hh0 hd0
        refine ⟨hc, hn, ?_⟩
        rw [hPortOff, hSrcBase]
        have hCEq : src.cStride = srcReg.port.chanStride := by
          rcases hSrcC with h1 | hEq
          · exact absurd h1 hc1
          · exact hEq
        rw [hCEq]
        rcases hSrcN with h1 | hEq
        · have hn0 : n = 0 := by omega
          subst hn0; simp
        · rw [hEq]; omega
    · have hn0 : n = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hn0 hd0
      refine ⟨hc, hh, ?_⟩
      rw [hPortOff, hSrcBase]
      have h1 : c * src.cStride = c * srcReg.port.chanStride := by
        rcases hSrcC with h1 | hEq
        · have hc0 : c = 0 := by omega
          subst hc0; simp
        · rw [hEq]
      have h2 : h * src.hStride = h * srcReg.port.rowStride := by
        rcases hSrcH with h1 | hEq
        · have hh0 : h = 0 := by omega
          subst hh0; simp
        · rw [hEq]
      rw [h1, h2]; simp
    · have hn0 : n = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hn0 hd0
      refine ⟨hh, hc, ?_⟩
      rw [hPortOff, hSrcBase]
      have h1 : c * src.cStride = c * srcReg.port.rowStride := by
        rcases hSrcC with h1 | hEq
        · have hc0 : c = 0 := by omega
          subst hc0; simp
        · rw [hEq]
      have h2 : h * src.hStride = h * srcReg.port.chanStride := by
        rcases hSrcH with h1 | hEq
        · have hh0 : h = 0 := by omega
          subst hh0; simp
        · rw [hEq]
      rw [h1, h2]; omega
    · by_cases hgt : inDims.c > inDims.h
      · simp only [hgt, ↓reduceIte] at hn hc hh hd hSrcH hSrcD ⊢
        have hn0 : n = 0 := by omega
        have hc0 : c = 0 := by omega
        subst hn0 hc0
        refine ⟨hh, hd, ?_⟩
        rw [hPortOff, hSrcBase]
        have h1 : h * src.hStride = h * srcReg.port.chanStride := by
          rcases hSrcH with h1 | hEq
          · have hh0 : h = 0 := by omega
            subst hh0; simp
          · rw [hEq]
        have h2 : d * src.dStride = d * srcReg.port.rowStride := by
          rcases hSrcD with h1 | hEq
          · have hd0 : d = 0 := by omega
            subst hd0; simp
          · rw [hEq]
        rw [h1, h2]; simp
      · simp only [hgt, ↓reduceIte] at hn hc hh hd hSrcH hSrcD ⊢
        have hn0 : n = 0 := by omega
        have hc0 : c = 0 := by omega
        subst hn0 hc0
        refine ⟨hd, hh, ?_⟩
        rw [hPortOff, hSrcBase]
        have h1 : h * src.hStride = h * srcReg.port.rowStride := by
          rcases hSrcH with h1 | hEq
          · have hh0 : h = 0 := by omega
            subst hh0; simp
          · rw [hEq]
        have h2 : d * src.dStride = d * srcReg.port.chanStride := by
          rcases hSrcD with h1 | hEq
          · have hd0 : d = 0 := by omega
            subst hd0; simp
          · rw [hEq]
        rw [h1, h2]; omega
  have hAllRead : (List.range sN).all (fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range inDims.w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro n hn c hc h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset n hn c hc h hh d hd x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩]; rfl
  -- Output coordinate bijection between 3D `dstReg` and 2D `dst`
  have hOutMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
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
    have hOffEq : dstReg.port.offset ch.val r.val col.val =
        dst.offset (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1
          (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 := by
      cases hli : dst.isL2
      · rw [(hDstRegInfo.2.2.2 hli).2.2]
        have ⟨hCStr, hNStr, _⟩ := hDstRegInfo.2.2.2 hli
        simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero,
          hSurfRow1, hSurfPlane1]
        rw [hsC] at hCStr; rw [hsN] at hNStr
        cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes, peRedOutDmaStride,
          hSurfRow1, hSurfPlane1] at hchLt hrLt hCStr hNStr ⊢
        · by_cases hc1 : inDims.c = 1
          · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt hCStr ⊢
            have hch0 : ch.val = 0 := by omega
            rw [hch0]; simp only [Nat.zero_mul, Nat.add_zero]
            rcases hCStr with hh1 | hEq
            · have hr0 : r.val = 0 := by omega
              rw [hr0]; simp
            · rw [hEq]
          · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt hCStr hNStr ⊢
            have hCEq : dst.cStride = outDims.h * 64 := by
              rcases hCStr with h | h
              · exact absurd h hc1
              · exact h
            rw [hCEq]
            rcases hNStr with hh1 | hEq
            · have hr0 : r.val = 0 := by omega
              rw [hr0]; simp
            · rw [hEq]; omega
        · have hr0 : r.val = 0 := by omega
          rw [hr0]; simp only [Nat.zero_mul, Nat.add_zero]
          rcases hCStr with hc1 | hEq
          · have hch0 : ch.val = 0 := by omega
            rw [hch0]; simp
          · rw [hEq]
        · have hch0 : ch.val = 0 := by omega
          rw [hch0]; simp only [Nat.zero_mul, Nat.add_zero]
          rcases hCStr with hh1 | hEq
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
          · rw [hEq]
        · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hchLt hrLt
          · have hch0 : ch.val = 0 := by omega
            have hr0 : r.val = 0 := by omega
            rw [hch0, hr0]; simp
          · have hch0 : ch.val = 0 := by omega
            have hr0 : r.val = 0 := by omega
            rw [hch0, hr0]; simp
      · rw [hDstRegInfo.2.2.1 hli]
        have ⟨_, hC1, hC0, hN1, hN0⟩ := hDstL2P hli
        simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero]
        cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes] at hchLt hrLt hsN hsC hOutC ⊢
        · by_cases hc1 : inDims.c = 1
          · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt hsN hsC hOutC ⊢
            have hch0 : ch.val = 0 := by omega
            rw [hch0, show outDims.c * 16 = 16 by rw [hOutC]]
            simp only [Nat.zero_mul, Nat.add_zero]
            by_cases hh1 : inDims.h > 1
            · rw [hC1 (by omega)]
            · have hr0 : r.val = 0 := by omega
              rw [hr0]; simp
          · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt hsN hsC hOutC ⊢
            rw [hC1 (by omega), show outDims.c * 16 = inDims.c * 16 by rw [hOutC]]
            by_cases hh1 : inDims.h > 1
            · rw [hN1 (by omega), hsC]; omega
            · have hr0 : r.val = 0 := by omega
              rw [hr0]; simp
        · have hr0 : r.val = 0 := by omega
          rw [hr0]; simp only [Nat.zero_mul, Nat.add_zero]
          by_cases hc1 : inDims.c > 1
          · rw [hC1 (by omega)]
          · have hch0 : ch.val = 0 := by omega
            rw [hch0]; simp
        · have hch0 : ch.val = 0 := by omega
          rw [hch0, show outDims.c * 16 = 16 by rw [hOutC]]
          simp only [Nat.zero_mul, Nat.add_zero]
          by_cases hh1 : inDims.h > 1
          · rw [hC1 (by omega)]
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
        · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hchLt hrLt
          · have hch0 : ch.val = 0 := by omega
            have hr0 : r.val = 0 := by omega
            rw [hch0, hr0]; simp
          · have hch0 : ch.val = 0 := by omega
            have hr0 : r.val = 0 := by omega
            rw [hch0, hr0]; simp
    refine ⟨?_, ?_, hOffEq, ?_⟩
    · rw [hsN]; cases rc <;> cases rh <;> simp only [peReduceAxes] at hchLt hrLt ⊢
      · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hrLt ⊢ <;> omega
      · simp
      · simp
      · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
    · rw [hsC]; cases rc <;> cases rh <;> simp only [peReduceAxes] at hchLt hrLt ⊢
      · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hchLt hrLt ⊢ <;> omega
      · exact hchLt
      · exact hrLt
      · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
    · intro h _ d _
      cases rc <;> cases rh <;> simp only [peRedHwToIn, peReduceAxes] at hchLt hrLt ⊢
      by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt ⊢
        have hch0 : ch.val = 0 := by omega
        rw [hch0]
      · simp [show (inDims.c == 1) = false by simp [hc1]]
  -- Write step (`writePeRedBuf`)
  let valFn (n c : Nat) : Option UInt16 :=
    let readIn (h d x : Nat) : UInt16 := (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000
    some (evalPeReduceCell sH sD inDims.w kind readIn)
  have hValMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      valFn n c = some (outT ch r col) := by
    intro ch r col
    have ⟨hn, hc, _, hCoordEq⟩ := hOutMap ch r col
    let nc := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
    dsimp only [valFn, outT, peReduceEvalTensor]
    rw [hsH, hsD]
    apply congrArg some
    apply evalPeReduceCell_congr
    intro h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset nc.1 hn nc.2 hc h (hsH ▸ hh) d (hsD ▸ hd) x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩, Option.getD_some]
    have hCEq := hCoordEq h (hsH ▸ hh) d (hsD ▸ hd)
    have hL1 := congrArg Prod.fst hCEq
    have hL2 := congrArg Prod.snd hCEq
    cases rc <;> cases rh <;> dsimp only [nc, peRedOutToHW] at hL1 hL2 hlC hlH ⊢
    · have hcIn : ch.val < inDims.c := hL1 ▸ hlC
      have hhIn : r.val < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
      congr 1 <;> (apply Fin.ext; first | exact hL1 | exact hL2 | rfl)
    · have hcIn : ch.val < inDims.c := hL1 ▸ hlC
      have hhIn : h < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
    · have hcIn : h < inDims.c := hL1 ▸ hlC
      have hhIn : r.val < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
    · by_cases hgt : inDims.c > inDims.h
      · simp only [hgt, ↓reduceIte] at hL1 hL2 ⊢
        have hcIn : h < inDims.c := hL1 ▸ hlC
        have hhIn : d < inDims.h := hL2 ▸ hlH
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
      · simp only [hgt, ↓reduceIte] at hL1 hL2 ⊢
        have hcIn : d < inDims.c := hL1 ▸ hlC
        have hhIn : h < inDims.h := hL2 ▸ hlH
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
  have hDstDmaSmall : dst.isL2 = false →
      (sC > 1 → 64 ≤ dst.cStride) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride) ∧ (sN ≤ 1 → dst.nStride = 0) :=
    fun h => let p := hDstDmaP h; ⟨fun hc => (p.2.2.1 hc).1, p.2.2.2.1, fun hn => (p.2.2.2.2.1 hn).1, p.2.2.2.2.2.1⟩
  have hDstDmaFull : dst.isL2 = false →
      (sC > 1 → 64 ≤ dst.cStride) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
      (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride) :=
    fun h => let p := hDstDmaP h; ⟨fun hc => (p.2.2.1 hc).1, p.2.2.2.1, fun hn => (p.2.2.2.2.1 hn).1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  have hDstL2Small : dst.isL2 = true → (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0) :=
    fun h => (hDstL2P h).2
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
    rw [Array.getD_eq_getD_getElem?]
    unfold writePeRedDstRegion
    rw [Array.getElem?_ofFn]
    rw [dite_eq_left_of_eq_true (eq_true hIdxLt)]
    simp only [Option.getD_some]
    rw [hMul, hOff, peRedDstPort_coordOf_offset hDstL2Small hDstDmaFull hn hc]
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
    rw [read_writePeRedDstRegion_disjoint buf hsPos.1 hsPos.2.1 hDstL2Small hDstDmaSmall hbEv hDisjB valFn]
    exact hM ch r col
  have hWriteStep : ∃ st', st.writePeRedBuf dst sN sC valFn = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
    rcases hOuts with ⟨y0, hy0⟩
    cases ht : dst.target with
    | inputSurf a sp =>
      cases hli : dst.isL2
      · exact absurd ht ((hDstDmaP hli).2.1 a sp)
      · exact absurd ((hDstL2P hli).1.symm.trans ht) (by simp)
    | outputSurf addr sp =>
      simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
      have hIsL2F : dst.isL2 = false := by
        cases hli : dst.isL2
        · rfl
        · exact absurd ((hDstL2P hli).1.symm.trans ht) (by simp)
      let y' := writePeRedDstRegion y0 dst sN sC (dst.extent sN sC) valFn
      let st' : ProgState := { st with outputs := #[(out0, y')] }
      have hTgtEq : dstReg.target = .outputSurf out0.sect.addr sp := hDstRegInfo.1.trans ht
      refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht, hy0]; simp [st', y'], ⟨y', rfl⟩,
        ⟨y', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame y0⟩,
        ⟨rfl, fun hne => absurd hTgtEq (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRow => by
          rw [hy0] at hy1
          have hy1' : y0 = y1 := by simpa using hy1
          have hy2' : y' = y2 := by simpa [st'] using hy2
          rw [← hy1', ← hy2']
          have hRegEq := (hDstRegInfo.2.2.2 hIsL2F).2.2
          rw [hRegEq, hSurfRow1, hSurfPlane1, hOutW] at hRow
          have hExtVal : (MemPort.mk .chw dst.base (outDims.h * 64) 64).extent outDims.c outDims.h 1 = outDims.c * outDims.h * 64 := by
            unfold MemPort.extent; exact hChwExt
          rw [hExtVal] at hRow
          have hDisjB := peRed_outChw_disjoint_of_inWrittenRow_false hRow
          have hExt2 : dst.extent sN sC = outDims.c * outDims.h * 64 := by
            rw [hExtEq, hRegEq, hSurfRow1, hSurfPlane1, hOutW]; exact hExtVal
          rw [← hExt2] at hDisjB
          exact read_writePeRedDstRegion_disjoint y0 hsPos.1 hsPos.2.1 hDstL2Small hDstDmaSmall hbEv hDisjB valFn⟩, ?_⟩
      intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
      cases hlt : liveReg.target with
      | inputSurf _ _ | l2 | scratch _ =>
        exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
      | outputSurf a2 sp2 =>
        simp only [ProgState.readBuf, hlt, hy0] at hRead
        by_cases ha : out0.sect.addr == a2
        · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
          simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
          unfold regionDisjointFromWrite at hDisj
          simp only [hTgtEq, hlt, targetsAlias, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
          exact ⟨y', by simp [ProgState.readBuf, hlt, st'], hPresDisj y0 liveReg liveD liveT hLiveV hDisj hMatch⟩
        · simp [ha] at hRead
    | l2 =>
      let l2' := writePeRedDstRegion st.l2 dst sN sC (dst.extent sN sC) valFn
      let st' : ProgState := { st with l2 := l2' }
      have hTgtEq : dstReg.target = .l2 := hDstRegInfo.1.trans ht
      refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
        ⟨l2', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.l2⟩,
        ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
          have : y1 = y2 := by have hEq := hy1.symm.trans hy2; simpa using hEq
          subst this; rfl⟩, ?_⟩
      intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
      cases hlt : liveReg.target with
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
      | l2 =>
        simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [hTgtEq, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨l2', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.l2 liveReg liveD liveT hLiveV hDisj hMatch⟩
    | scratch sz =>
      let sc' := writePeRedDstRegion st.scratch dst sN sC (dst.extent sN sC) valFn
      let st' : ProgState := { st with scratch := sc' }
      have hTgtEq : dstReg.target = .scratch sz := hDstRegInfo.1.trans ht
      refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
        ⟨sc', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.scratch⟩,
        ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
          have : y1 = y2 := by have hEq := hy1.symm.trans hy2; simpa using hEq
          subst this; rfl⟩, ?_⟩
      intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
      cases hlt : liveReg.target with
      | inputSurf _ _ | outputSurf _ _ | l2 =>
        exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
      | scratch _ =>
        simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [hTgtEq, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨sc', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.scratch liveReg liveD liveT hLiveV hDisj hMatch⟩
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := hWriteStep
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
      rw [hss] at hL2Ok
      simp only [hDstTgtL2, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepPeReduce
    have hOvlCond : memTargetsAlias src.target dst.target = true →
        (dst.base + dst.extent sN sC ≤ src.base || src.base + src.extent sN sC sH sD inDims.w ≤ dst.base) = true := by
      intro hAl
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hNoSameOvl hAl
    have hDecSrcSt' : (match src.target with
        | .l2 => pure none
        | _ => do
          let lo := (← Machine.reg ws regSrc1Base "source port L2 staging base").toNat
          let row := (← Machine.reg ws regSrc1RowStride "source port L2 staging row stride").toNat
          let size := alignUp (th * row) 64
          some <$> Machine.checkStageRange lo size "source port") = .ok srcStage? := hDecSrcSt
    have hDecDstSt' : (match dst.target with
        | .l2 => pure none
        | _ => do
          let lo := (← Machine.reg ws regResBase "result port L2 staging base").toNat
          some <$> Machine.checkStageRange lo 2048 "result port") = .ok dstStage? := hDecDstSt
    have hL2Ok' :
        checkIntraTaskL2
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
            | _ => []) ++
           (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
           (match dst.target with
            | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
            | _ => []) ++
           (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok () := by
      cases hst : src.target <;> cases hdt : dst.target <;>
        (simp only [hst, hdt] at hL2Ok ⊢; exact hL2Ok)
    have hWb' :
        st.writePeRedBuf dst sN sC (fun n c =>
          some (evalPeReduceCell sH sD inDims.w kind fun h d x =>
            (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000)) = .ok st' := hWb
    have hTail :
        (do
          let l2Accs : List L2Access :=
            (match src.target with
             | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
             | _ => []) ++
            (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
            (match dst.target with
             | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
             | _ => []) ++
            (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
          checkIntraTaskL2 l2Accs
          let srcBuf ← st.readBuf src.target
          let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
          if !(List.range sN).all (fun n => (List.range sC).all fun c =>
               (List.range sH).all fun h => (List.range sD).all fun d =>
               (List.range inDims.w).all fun x => (readOpt n c h d x).isSome) then
            .error "input element read by the task holds no value"
          let st1 ← st.writePeRedBuf dst sN sC fun n c =>
            let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
            some (evalPeReduceCell sH sD inDims.w kind readIn)
          pure { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) }) =
        .ok { st' with l2 := poisonRanges st'.l2 stages' } := by
      simp only [bind, Except.bind, pure, Except.pure, hL2Ok', hReadSrc, hAllRead,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWb', stages']
    have hAfterOvl' :
        (do
          let srcStage? ← match src.target with
            | .l2 => pure none
            | _ =>
              let lo := (← reg ws regSrc1Base "source port L2 staging base").toNat
              let row := (← reg ws regSrc1RowStride "source port L2 staging row stride").toNat
              let size := alignUp (th * row) 64
              some <$> checkStageRange lo size "source port"
          let dstStage? ← match dst.target with
            | .l2 => pure none
            | _ =>
              let lo := (← reg ws regResBase "result port L2 staging base").toNat
              some <$> checkStageRange lo 2048 "result port"
          let l2Accs : List L2Access :=
            (match src.target with
             | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
             | _ => []) ++
            (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
            (match dst.target with
             | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
             | _ => []) ++
            (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
          checkIntraTaskL2 l2Accs
          let srcBuf ← st.readBuf src.target
          let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
          if !(List.range sN).all (fun n => (List.range sC).all fun c =>
               (List.range sH).all fun h => (List.range sD).all fun d =>
               (List.range inDims.w).all fun x => (readOpt n c h d x).isSome) then
            .error "input element read by the task holds no value"
          let st1 ← st.writePeRedBuf dst sN sC fun n c =>
            let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
            some (evalPeReduceCell sH sD inDims.w kind readIn)
          pure { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) }) =
        .ok { st' with l2 := poisonRanges st'.l2 stages' } := by
      have finishDst : ∀ (sS : Option L2Range), srcStage? = sS →
          (do
            let dstStage? ← match dst.target with
              | .l2 => pure none
              | _ =>
                let lo := (← reg ws regResBase "result port L2 staging base").toNat
                some <$> checkStageRange lo 2048 "result port"
            let l2Accs : List L2Access :=
              (match src.target with
               | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
               | _ => []) ++
              (sS.map fun r => { range := r, isWrite := true : L2Access }).toList ++
              (match dst.target with
               | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
               | _ => []) ++
              (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
            checkIntraTaskL2 l2Accs
            let srcBuf ← st.readBuf src.target
            let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
            if !(List.range sN).all (fun n => (List.range sC).all fun c =>
                 (List.range sH).all fun h => (List.range sD).all fun d =>
                 (List.range inDims.w).all fun x => (readOpt n c h d x).isSome) then
              .error "input element read by the task holds no value"
            let st1 ← st.writePeRedBuf dst sN sC fun n c =>
              let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
              some (evalPeReduceCell sH sD inDims.w kind readIn)
            pure { st1 with l2 := poisonRanges st1.l2 (sS.toList ++ dstStage?.toList) }) =
          .ok { st' with l2 := poisonRanges st'.l2 stages' } := by
        intro sS hsSEq; subst hsSEq
        cases hdt : dst.target with
        | l2 =>
          rw [hdt] at hDecDstSt'
          simp only [pure, Except.pure, Except.ok.injEq] at hDecDstSt'; subst hDecDstSt'
          simp only [hdt, bind, Except.bind, pure, Except.pure] at hTail ⊢
          exact hTail
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          rw [hdt] at hDecDstSt'
          obtain ⟨loW, hLo, hR1⟩ := except_bind_ok_dag hDecDstSt'
          simp only [Functor.map, Except.map] at hR1
          cases hChk : checkStageRange loW.toNat 2048 "result port" with
          | error _ => rw [hChk] at hR1; cases hR1
          | ok r =>
            rw [hChk] at hR1; cases hR1
            simp only [hdt, hLo, hChk, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at hTail ⊢
            exact hTail
      cases hst : src.target with
      | l2 =>
        rw [hst] at hDecSrcSt'
        simp only [pure, Except.pure, Except.ok.injEq] at hDecSrcSt'
        have hF := finishDst none hDecSrcSt'.symm
        simp only [hst, bind, Except.bind, pure, Except.pure] at hF ⊢
        exact hF
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        rw [hst] at hDecSrcSt'
        obtain ⟨loW, hLo, hR1⟩ := except_bind_ok_dag hDecSrcSt'
        obtain ⟨rowW, hRow, hR2⟩ := except_bind_ok_dag hR1
        simp only [Functor.map, Except.map] at hR2
        cases hChk : checkStageRange loW.toNat (alignUp (th * rowW.toNat) 64) "source port" with
        | error _ => rw [hChk] at hR2; cases hR2
        | ok r =>
          rw [hChk] at hR2
          have hS : srcStage? = some r := (Except.ok.inj hR2).symm
          have hF := finishDst (some r) hS
          simp only [hst, hLo, hRow, hChk, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at hF ⊢
          exact hF
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hTh, hPeTile, hKindDec,
        hDecSrc, hDecDst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      by_cases hAl : memTargetsAlias src.target dst.target = true
      · simp only [hAl, hOvlCond hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hAfterOvl'
      · simp only [hAl]
        exact hAfterOvl'
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hTh, hPeTile, hv, hKindDec,
        hDecSrc, hDecDst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      by_cases hAl : memTargetsAlias src.target dst.target = true
      · simp only [hAl, hOvlCond hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hAfterOvl'
      · simp only [hAl]
        exact hAfterOvl'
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
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, h, w⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  obtain ⟨dwW, hDwReg, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨chanCount, hChanDec, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hChanEq, hVal5⟩ := except_bind_ok_dag hVal4; have hChanEq := beq_iff_eq.mp (guardOk_ok_dag hChanEq)
  obtain ⟨neComW, hNeComReg, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨nKind, hKindDec, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨wide3x3, hWideDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨_, hNcOk, hVal9⟩ := except_bind_ok_dag hVal8
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨neTileW, hNeTileReg, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨ocg, hOcgDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨_, hOcg3, hVal12⟩ := except_bind_ok_dag hVal11; have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  obtain ⟨th, hTh, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨_, hSrc2, hVal14⟩ := except_bind_ok_dag hVal13
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec2, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hKindEq, hVal16⟩ := except_bind_ok_dag hVal15
  have hKindEq : dKind = kind := neChannelReduceKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hSrcEq, hVal18⟩ := except_bind_ok_dag hVal17; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨_, hOutMatch, hVal20⟩ := except_bind_ok_dag hVal19; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨srcStage?, hDecSrcSt, hVal22⟩ := except_bind_ok_dag hVal21
  obtain ⟨dstStage?, hDecDstSt, hVal23⟩ := except_bind_ok_dag hVal22
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal23
  cases hPure
  have hOutEq : outDims = { c := 1, h := inDims.h, w := inDims.w } := by
    cases outDims; simp only [TensorDims.mk.injEq] at hOutC hOutH hOutW ⊢; exact ⟨hOutC, hOutH, hOutW⟩
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, by rw [hOutC, hOutH, hOutW]; exact hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < inDims.h) (x : Nat) (hx : x < inDims.w),
      srcBuf.getD (src.port.offset ch y x / 2) none = some (t ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := inDims) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
  have hAllRead : Machine.allCoords inDims.c inDims.h inDims.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalNeChannelReducePixel inDims.c kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalNeChannelReducePixel_congr
    intro c hc
    have hyIn : oy.val < inDims.h := hOutH ▸ oy.isLt
    have hxIn : ox.val < inDims.w := hOutW ▸ ox.isLt
    rw [hSrcElem c hc oy.val hyIn ox.val hxIn]
    simp [readIn, hc, hyIn, hxIn]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun _ oy ox => some (evalNeChannelReducePixel inDims.c kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox))
    hPixelEq
  have hWb' : st.writeBuf dst.target dst.port 1 inDims.h inDims.w
      (fun _ oy ox => some (evalNeChannelReducePixel inDims.c kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox)) = .ok st' := by
    rw [← hOutC, ← hOutH, ← hOutW]; exact hWb
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c inDims.h inDims.w dst 1 inDims.h inDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c inDims.h inDims.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      rw [hOutC, hOutH, hOutW]
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent 1 inDims.h inDims.w)) true ∈
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeChannelReduce
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hDwReg, hChanDec, hChanEq, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb', stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hDwReg, hChanDec, hChanEq, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hv, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb', stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagViewCopy_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hNorm : TensorNormed dims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims t ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
  obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal; have hClsRaw := guardOk_ok_dag hClsRaw
  obtain ⟨_, hDwReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hDwDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hPgi, hVal⟩ := except_bind_ok_dag hVal; have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
  obtain ⟨_, hNcReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hKindDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hWideDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hNcOk, hVal⟩ := except_bind_ok_dag hVal
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  obtain ⟨_, hNtReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOcgDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOcg, hVal⟩ := except_bind_ok_dag hVal; have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
  obtain ⟨_, hOpReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hNoShDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hReluDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hLutDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hBits, hVal⟩ := except_bind_ok_dag hVal
  have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
  rcases hBits with ⟨⟨hNoSh, hLut0⟩, hRelu0⟩
  obtain ⟨_, hScReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hScDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSc, hOne⟩ := except_bind_ok_dag hVal; have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
  have hFunEq : (fun ch r col => neNorm (t ch r col)) = t :=
    funext fun ch => funext fun r => funext fun col => hNorm ch r col
  rw [hFunEq] at hDstM
  have hClsNeOrView : classifyTask task = .neView ∨ classifyTask task = .neAct := by
    simp only [Bool.or_eq_true] at hClsRaw
    exact hClsRaw.imp taskKind_eq_of_beq taskKind_eq_of_beq
  refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
  unfold Machine.stepTask
  rcases hClsNeOrView with hCls | hCls <;>
  · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
      hLutDec, hLut0, hRelu0, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

private theorem liveStateMatch_after_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {outId : ValueId} {outDims : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 outDims} {isNormed : Bool}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT)
    (hNorm : isNormed = true → TensorNormed outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims, isNormed) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st' := by
  refine ⟨hOuts', ?_⟩
  intro v reg d normed hm
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hDstV, outT, by simp [lookupDagVal], hDstM, hNorm⟩
  · have hmLoc := (List.mem_filter.mp hm').1
    have ⟨hRegV, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
    have hDisj := checkDisjointAll_elim hDisjAll v reg d normed hmLoc
    have hStDisj := checkStageDisjointAll_elim hStageAll v reg d normed hmLoc
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hRegV, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup],
      hFrame reg d t hRegV hRegM hDisj hStDisj, hRegN⟩

private theorem lookupDagVal_none_of_shape_none {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with | none => rfl | some _ => simp [hl] at h

private theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    {forbidOutputSurf : Bool}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
      forbidOutputSurf = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' ∧
      st'.inputs = st.inputs ∧
      (forbidOutputSurf = true → st'.outputs = st.outputs) := by
  unfold validateDagStep at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
  obtain ⟨⟨dst, stages⟩, hBody, hTail0⟩ := except_bind_ok_dag hVal; dsimp only at hTail0
  obtain ⟨hNoOutF, hTail⟩ := guardForbidOutputSurf_ok hTail0
  obtain ⟨_, hDisjAll, hTail2⟩ := except_bind_ok_dag hTail
  obtain ⟨_, hStageAll, hPure⟩ := except_bind_ok_dag hTail2; cases hPure
  have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
      (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
      (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
    unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]
  unfold validateDagNodeTask at hBody
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcDims, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcDims = dims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg dims srcNorm (lookupLoc_mem hLocIn)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv) := by
      simp [evalDagNode, htLookup]
    have hOutNorm : TensorNormed dims (fun ch r col => evalDagUnaryOp op (t ch r col)) :=
      fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)
    cases op with
    | peAbs =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := except_bind_ok_dag hBody; have hOpFind := requireSome_ok_dag hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := except_bind_ok_dag hBody; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .abs)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peSquare =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := except_bind_ok_dag hBody; have hOpFind := requireSome_ok_dag hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := except_bind_ok_dag hBody; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .square)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        show (peOpSquareValue == peOpAbsValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peChain inScale bias scale =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hNoOp, hBody⟩ := except_bind_ok_dag hBody; have hNoOp := requireNone_ok_dag hNoOp
      obtain ⟨_, hAnyC, hBody⟩ := except_bind_ok_dag hBody; have hAnyC := guardOk_ok_dag hAnyC
      obtain ⟨_, hInS, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hBias, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScale, hOne⟩ := except_bind_ok_dag hBody
      have hcInS := checkChainReg_sound_dag hInS
      have hcBias := checkChainReg_sound_dag hBias
      have hcScale := checkChainReg_sound_dag hScale
      have hNotAllNone :
          ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
        cases inScale <;> cases bias <;> cases scale <;> simp at hAnyC ⊢
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne
          (peF16Chain
            (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp, hcInS, hcBias, hcScale,
        hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | neAct actOp =>
      obtain ⟨_, hClsRaw, hBody⟩ := except_bind_ok_dag hBody2
      have hClsRaw := guardOk_ok_dag hClsRaw
      obtain ⟨_, hDwReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hDwDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hPgi, hBody⟩ := except_bind_ok_dag hBody; have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
      obtain ⟨_, hNcReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hKindDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hWideDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hNcOk, hBody⟩ := except_bind_ok_dag hBody
      have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
      obtain ⟨_, hNtReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hOcgDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hOcg, hBody⟩ := except_bind_ok_dag hBody; have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
      obtain ⟨_, hOpReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hNoShDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hReluDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hLutDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScDec, hBody⟩ := except_bind_ok_dag hBody
      have hClsNeOrView : classifyTask task = .neAct ∨ classifyTask task = .neView := by
        cases actOp <;> simp only [Bool.or_eq_true] at hClsRaw
        · rcases hClsRaw with h1 | h2
          · exact Or.inl (taskKind_eq_of_beq h1)
          · exact Or.inr (taskKind_eq_of_beq h2)
        all_goals exact Or.inl (taskKind_eq_of_beq hClsRaw)
      cases hExp : expectedLutConfig? actOp with
      | none =>
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hBody⟩ := except_bind_ok_dag hBody
        have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
        obtain ⟨_, hSc, hOne⟩ := except_bind_ok_dag hBody
        have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
        cases hop : actOp with
        | copy =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neNorm
          refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ ch r col => neNorm_neNorm _) hFrame hDisjAll hStageAll,
            hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neRelu
          refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ ch r col => neNorm_neRelu _) hFrame hDisjAll hStageAll,
            hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
        | generalLut _ _ _ =>
          simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
      | some cfg =>
        rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hBody⟩ := except_bind_ok_dag hBody
        have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨hLut1, hRelu0⟩
        obtain ⟨_, hSc, hBody⟩ := except_bind_ok_dag hBody
        have hSc := guardOk_ok_dag hSc; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
        rcases hSc with ⟨hScEq, hScFin⟩
        obtain ⟨tbl, hLutTbl, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hTblEq, hBodyAfterTbl⟩ := except_bind_ok_dag hBody
        have hTblEq := beq_iff_eq.mp (guardOk_ok_dag hTblEq); subst hTblEq
        cases hSh : expShift? with
        | none =>
          simp only [hSh] at hBodyAfterTbl
          obtain ⟨_, hNoSh, hOne⟩ := except_bind_ok_dag hBodyAfterTbl
          have hNoSh := beq_iff_eq.mp (guardOk_ok_dag hNoSh)
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale none u false)
          have hFunEq : (fun ch r col => tbl.eval expPreScale none (t ch r col) false) =
              (fun ch r col => evalDagUnaryOp (.neAct actOp) (t ch r col)) :=
            funext fun ch => funext fun r => funext fun col =>
              lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)
          rw [hFunEq] at hDstM
          refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
            hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, bne_self_eq_false,
              beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
        | some expShift =>
          simp only [hSh] at hBodyAfterTbl
          obtain ⟨_, hNoSh, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          have hNoSh := beq_iff_eq.mp (guardOk_ok_dag hNoSh)
          obtain ⟨_, hSeReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          obtain ⟨_, hSeDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          obtain ⟨_, hSe1, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          have hSe1 := beq_iff_eq.mp (guardOk_ok_dag hSe1)
          obtain ⟨_, hSbReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          obtain ⟨_, hSbDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
          obtain ⟨_, hSb, hOne⟩ := except_bind_ok_dag hBodyAfterTbl
          have hSb := guardOk_ok_dag hSb; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
          rcases hSb with ⟨hSbEq, hSbFin⟩
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
          have hFunEq : (fun ch r col => tbl.eval expPreScale (some expShift) (t ch r col) false) =
              (fun ch r col => evalDagUnaryOp (.neAct actOp) (t ch r col)) :=
            funext fun ch => funext fun r => funext fun col =>
              lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)
          rw [hFunEq] at hDstM
          refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
            hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1,
              hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨xReg, xD, xNorm⟩, hLocX, hBody1⟩ := except_bind_ok_dag hBody
    have hLocX := requireSome_ok_dag hLocX; dsimp only at hBody1
    obtain ⟨⟨zReg, zD, zNorm⟩, hLocZ, hBody2⟩ := except_bind_ok_dag hBody1
    have hLocZ := requireSome_ok_dag hLocZ; dsimp only at hBody2
    obtain ⟨_, hDms, hBody3⟩ := except_bind_ok_dag hBody2
    have ⟨hxEq, hzEq⟩ : xD = xDims ∧ zD = zDims := of_decide_eq_true (guardOk_ok_dag hDms)
    rcases hxEq.symm with rfl; rcases hzEq.symm with rfl
    obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody3; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeEq, hTwo⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
    have ⟨_, tx, htxLookup, hxM, _⟩ := hInv.2 xId xReg xDims xNorm (lookupLoc_mem hLocX)
    have ⟨_, tz, htzLookup, hzM, _⟩ := hInv.2 zId zReg zDims zNorm (lookupLoc_mem hLocZ)
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT]; split <;> exact neNorm_peF16Binary _ _ _
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrc_sound ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hTwo
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims outT,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hConv⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv
      have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act) =
          some ((outId, ⟨outDims, fun ch r col =>
            act.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sy sx pt pl isDw
              (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
              (fun oc ci tp => weights.getD ((oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000)
              ch.val r.val col.val)⟩) :: vEnv) := by
        simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl
      refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
          (fun _ ch r col => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hStep
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hPool⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    have hEval : evalDagNode vEnv (.pePool inId outId inDims outDims kh kw sy sx pt pl kind) =
        some ((outId, ⟨outDims, fun ch r col =>
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            ch.val r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hPool⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    have hEval : evalDagNode vEnv (.nePool inId outId inDims outDims kh kw sy sx pt pl kind) =
        some ((outId, ⟨outDims, fun ch r col =>
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            ch.val r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hRed⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    have hEval : evalDagNode vEnv (.peReduce inId outId inDims outDims rc rh kind) =
        some ((outId, ⟨outDims, peReduceEvalTensor inDims outDims rc rh kind t⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalPeReduceCell _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hRed⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    have hEval : evalDagNode vEnv (.neChannelReduce inId outId inDims outDims kind) =
        some ((outId, ⟨outDims, fun _ r col =>
          evalNeChannelReducePixel inDims.c kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalNeChannelReducePixel _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | cSlice _ _ _ _ _ => cases hBody
  | cConcat _ _ _ _ => cases hBody

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases hStep : Machine.stepTask hwx info totalTasks start t st with
    | error e => rfl
    | ok st' =>
      have ih := runTasksFrom_append_dag hwx info totalTasks (start + 1) ts1 ts2 st'
      have hIdx : start + (t :: ts1).length = start + 1 + ts1.length := by simp; omega
      rw [hIdx]; exact ih

private theorem validateDagCSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagCSliceSubview loc inId inDims outDims cStart taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal
  obtain ⟨⟨srcReg, srcD, srcNorm'⟩, hLocIn, hVal1⟩ := except_bind_ok_dag hVal
  have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
  rcases hDimsEq.symm with rfl
  obtain ⟨_, hLay, hVal3⟩ := except_bind_ok_dag hVal2; have hLay := memLayout_eq_of_beq (guardOk_ok_dag hLay)
  obtain ⟨_, _, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hCanonEq, hPure⟩ := except_bind_ok_dag hVal4
  have hCanonEq := guardOk_ok_dag hCanonEq
  cases hPure
  have ⟨hSrcV, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
  have hr64 : surfRow inDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane inDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hBase64 : srcReg.port.base % 64 = 0 := by
    have := hSrcV.2.2.2; unfold memPortStridesOk at this; rw [hLay] at this; exact this.1
  have hSubBase64 : (srcReg.port.base + cStart * surfPlane inDims) % 64 = 0 := by
    have h1 : (cStart * surfPlane inDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
    omega
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims,
                  chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨hSubBase64, hr64, hp64, by rw [hW]; exact alignUp64_ge (2 * inDims.w), by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane inDims)
      (surfPlane inDims) (surfRow inDims)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    have hC := memRegionEquiv_offset hCanonEq (show cStart + ch.val < inDims.c by omega) (by omega : r.val < inDims.h) (x := col.val)
    rw [hC]
    simp only [MemPort.offset, Nat.add_mul]; omega
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

private theorem checkZeroCopyCConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {cOff : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId cOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        (∀ (ch : Nat) (_hch : ch < cConcatSumC inDims) (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col) ∧
          (allNorm = true → neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col))
  | _, [], [], allNorm, _, _, hVal => by
    cases hVal
    exact ⟨[], rfl, fun ch hch => by simp [cConcatSumC] at hch⟩
  | _, [], _ :: _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, hlen, _, _ => by cases hlen
  | cOff, v :: vs, d :: ds, allNorm, hlen, hAllD, hVal => by
    unfold checkZeroCopyCConcatSlices at hVal
    obtain ⟨⟨reg, d', normed⟩, hLocV, hVal1⟩ := except_bind_ok_dag hVal
    have hLocV := requireSome_ok_dag hLocV; dsimp only at hVal1
    obtain ⟨_, hDEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDEq : d' = d := of_decide_eq_true (guardOk_ok_dag hDEq)
    rcases hDEq.symm with rfl
    obtain ⟨_, hRegEq, hVal3⟩ := except_bind_ok_dag hVal2; have hRegEq := guardOk_ok_dag hRegEq
    obtain ⟨restNorm, hRestVal, hPure⟩ := except_bind_ok_dag hVal3; cases hPure
    have ⟨_, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed (lookupLoc_mem hLocV)
    obtain ⟨tsRest, hTsRest, hRestElems⟩ :=
      checkZeroCopyCConcatSlices_sound hInv hRead (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    have hRegM' := memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM
    rcases hRegM' with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead)
    subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, ?_, ?_⟩
    · unfold lookupDagConcatInputs
      rw [htLookup, hTsRest]
      have hc : d.h = outDims.h ∧ d.w = outDims.w := ⟨hhD, hwD⟩
      simp [hc]
    · intro ch hch r col
      dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            t ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ := by
          unfold evalConcatPixel
          have hc : ch < d.c ∧ outDims.h = d.h ∧ outDims.w = d.w := ⟨hlt, hhD.symm, hwD.symm⟩
          simp [hc]
        rw [hEvalEq]
        have hOffEq : (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset
              (cOff + ch) r.val col.val =
            (MemPort.mk .chw (parentBase + cOff * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset ch r.val col.val := by
          simp only [MemPort.offset, Nat.add_mul]; omega
        dsimp only
        rw [hOffEq]
        refine ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩, fun hAN => ?_⟩
        simp only [Bool.and_eq_true] at hAN
        exact hRegN hAN.1 _ _ _
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col := by
          have hc : ¬(ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) := fun h => hlt h.1
          change (if h : ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w then
            t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
            else evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col) = _
          rw [dite_eq_right_of_eq_false (eq_false hc)]
        rw [hEvalEq]
        have hIdxEq : cOff + ch = (cOff + d.c) + (ch - d.c) := by omega
        rw [hIdxEq]
        have ⟨hE, hN⟩ := hRestElems (ch - d.c) (by omega) r col
        exact ⟨hE, fun hAN => hN (by simp only [Bool.and_eq_true] at hAN; exact hAN.2)⟩

private theorem validateDagMatCConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {taskId cOff nextTaskId : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st →
      st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) ∧
        (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], [], tasks, restTasks, st, buf0, prevVal, _, _, hInv, hRead0, hPrev, hVal => by
    cases hVal
    exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
      fun ch hch => by simp [cConcatSumC] at hch, rfl, fun _ => rfl⟩
  | _, _, _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, v :: vs, d :: ds, task :: tasks, restTasks, st, buf0, prevVal,
      hlen, hAllD, hInv, hRead0, hPrev, hVal => by
    unfold validateDagMatCConcatRest at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocV, hVal1⟩ := except_bind_ok_dag hVal
    have hLocV := requireSome_ok_dag hLocV; dsimp only at hVal1
    obtain ⟨_, hDEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDEq : srcD = d := of_decide_eq_true (guardOk_ok_dag hDEq)
    rcases hDEq.symm with rfl
    obtain ⟨_, hNormOk, hVal3⟩ := except_bind_ok_dag hVal2; have hNormOk := guardOk_ok_dag hNormOk
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
    obtain ⟨_, hDstEq, hVal5⟩ := except_bind_ok_dag hVal4; have hDstEq := guardOk_ok_dag hDstEq
    obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
    have ⟨hcD, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    have hDstM1' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1
    rcases hDstM1' with ⟨buf1, hRead1, hElem1⟩
    have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
      refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hmk)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩
    -- Prove `buf1` preserves all earlier channels `ch' < cOff`
    have hPrev1 : ∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col) := by
      intro ch' hch' r col
      -- Use `hOutPres1` (if outputSurf) or `hFrame1` via a synthetic `MemRegion` of 1×1×1 at `ch'`?
      -- Even cleaner: build a 1-channel `RegionMatches` or directly inspect `dstTgt`!
      have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      have hDstBaseEq : dst.port.base = dstBase + cOff * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
      have hBase64 : dstBase % 64 = 0 := by
        have h1 : dst.port.base % 64 = 0 := by
          have := hDstV.2.2.2; unfold memPortStridesOk at this
          rw [(memRegionEquiv_elim hDstEq).2.1] at this; exact this.1
        have h2 : (cOff * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
        omega
      let sliceReg : MemRegion := {
        target := dstTgt
        port := { layout := .chw, base := dstBase + ch' * surfPlane outDims,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims }
      }
      have hSliceBase64 : (dstBase + ch' * surfPlane outDims) % 64 = 0 := by
        have h2 : (ch' * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
        omega
      let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
      have hSliceV : RegionValid sliceReg sliceD :=
        ⟨by dsimp only [sliceD]; omega, hOutPos.2.1, hOutPos.2.2,
          ⟨hSliceBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
      let sliceT : Tensor UInt16 sliceD := fun _ r' col' => prevVal ch' r' col'
      have hSliceM : RegionMatches st sliceReg sliceD sliceT := by
        refine ⟨buf0, hRead0, fun ch0 r' col' => ?_⟩
        have h0 : ch0.val = 0 := by have := ch0.isLt; dsimp only [sliceD] at this; omega
        have hOff : sliceReg.port.offset ch0.val r'.val col'.val =
            (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r'.val col'.val := by
          simp only [sliceReg, MemPort.offset, h0, Nat.zero_mul, Nat.add_zero]
        rw [hOff]
        exact hPrev ch' hch' r' col'
      have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
        unfold regionDisjointFromWrite
        have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
          unfold MemPort.extent
          simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hrowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
          have h1 : 2 * outDims.w + (outDims.h - 1) * surfRow outDims ≤ outDims.h * surfRow outDims := by
            have hhh : outDims.h * surfRow outDims = surfRow outDims + (outDims.h - 1) * surfRow outDims := by
              cases hh : outDims.h with
              | zero => omega
              | succ h' => simp [Nat.succ_mul, Nat.add_comm]
            omega
          have hle := alignUp64_le_of_le_dvd h1 hp64
          exact hle
        have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
          rw [hDstBaseEq]
          have hstep : (ch' + 1) * surfPlane outDims ≤ cOff * surfPlane outDims :=
            Nat.mul_le_mul_right _ hch'
          rw [Nat.add_mul, Nat.one_mul] at hstep
          have hBaseEq : sliceReg.port.base = dstBase + ch' * surfPlane outDims := rfl
          rw [hBaseEq]
          omega
        split
        · rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr hHiLe
      have hSliceM1 := hFrame1 sliceReg sliceD sliceT hSliceV hSliceM hSliceDisj
        (fun hL2 => absurd hL2 hNotL2)
      rcases hSliceM1 with ⟨buf1', hRead1', hElem1'⟩
      have hEqBuf : buf1' = buf1 := Except.ok.inj (hRead1'.symm.trans hRead1)
      subst hEqBuf
      have hOff : sliceReg.port.offset 0 r.val col.val =
          (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val := by
        simp only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero]
      dsimp only
      rw [← hOff]
      exact hElem1' ⟨0, by dsimp only [sliceD]; omega⟩ r col
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if h : ch' < cOff then prevVal ch' r col
      else if h2 : ch' - cOff < d.c then
        t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
      else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' r.val col.val / 2) none = some (nextPrev ch' r col) := by
      intro ch' hch' r col
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceDIte]
        exact hPrev1 ch' hlt r col
      · have hlt2 : ch' - cOff < d.c := by omega
        simp only [nextPrev, hlt, hlt2, ↓reduceDIte]
        have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset
              ch' r.val col.val =
            (MemPort.mk .chw (dstBase + cOff * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset (ch' - cOff) r.val col.val := by
          simp only [MemPort.offset]
          have hmul : cOff * surfPlane outDims + (ch' - cOff) * surfPlane outDims =
              ch' * surfPlane outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        rw [hOffEq]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hInF, hOutF⟩ :=
      validateDagMatCConcatRest_sound hNotL2 hOutPos (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF, ?_, by simp [hTasksRest],
      by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · unfold lookupDagConcatInputs
      rw [htLookup, hTsRest]
      have hc : d.h = outDims.h ∧ d.w = outDims.w := ⟨hhD, hwD⟩
      simp [hc]
    · intro ch' hch' r col
      have h1 := hPrevF ch' (by omega) r col
      simpa [nextPrev, hch'] using h1
    · intro ch hch r col
      dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            t ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ := by
          unfold evalConcatPixel
          have hc : ch < d.c ∧ outDims.h = d.h ∧ outDims.w = d.w := ⟨hlt, hhD.symm, hwD.symm⟩
          simp [hc]
        rw [hEvalEq]
        have h1 := hPrevF (cOff + ch) (by omega) r col
        have hnotLt : ¬(cOff + ch < cOff) := by omega
        have hsub : cOff + ch - cOff = ch := by omega
        simpa [nextPrev, hnotLt, hsub, hlt] using h1
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col := by
          have hc : ¬(ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) := fun h => hlt h.1
          change (if h : ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w then
            t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
            else evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col) = _
          rw [dite_eq_right_of_eq_false (eq_false hc)]
        rw [hEvalEq]
        have hIdxEq : cOff + ch = (cOff + d.c) + (ch - d.c) := by omega
        rw [hIdxEq]
        exact hRestF (ch - d.c) (by omega) r col

-- ============================================================================
-- 3b. SOK Channel-Split Dense Conv Soundness (Pattern 1A & Pattern 1B)
-- ============================================================================

private theorem array_extract_getD {α : Type} (arr : Array α) (lo hi idx : Nat) (d : α)
    (hHi : hi ≤ arr.size) (hIdx : idx < hi - lo) :
    (arr.extract lo hi).getD idx d = arr.getD (lo + idx) d := by
  have hSz : (arr.extract lo hi).size = hi - lo := by
    rw [Array.size_extract]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
  simp [Array.getElem_extract]

/-- Every collected SOK output slice `(r, sd, c0)` is valid and matches the corresponding
    channel slice `[c0, c0 + sd.c)` of `fullOutT` in `st`. -/
def SokSlicesMatch (st : ProgState) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (slices : List (MemRegion × TensorDims × Nat)) : Prop :=
  ∀ r sd c0, (r, sd, c0) ∈ slices →
    ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : c0 + sd.c ≤ outDims.c),
      RegionValid r sd ∧
      RegionMatches st r sd (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hH ▸ row.isLt⟩
          ⟨col.val, hW ▸ col.isLt⟩)

/-- Contiguous partition of channel interval `[lo, hi)` by a list of SOK slices. -/
def SokPartition : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (_, sd, c0) :: rest =>
    c0 = lo ∧ 0 < sd.c ∧ c0 + sd.c ≤ hi ∧ SokPartition (c0 + sd.c) hi rest

private theorem sokPartition_snoc :
    ∀ {lo mid hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)])
  | lo, mid, hi, [], _, _, hP, hc, hEq => by
    dsimp only [SokPartition] at hP ⊢
    subst hP; exact ⟨rfl, hc, by omega, hEq⟩
  | lo, mid, hi, (r0, sd0, c0) :: rest, r, sd, ⟨h1, h2, h3, hRest⟩, hc, hEq => by
    exact ⟨h1, h2, by omega, sokPartition_snoc hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {lo hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c
  | _, _, [], _, hP, hLo, hHi => by dsimp only [SokPartition] at hP; omega
  | _, _, (r0, sd0, c0) :: rest, ch, ⟨h1, h2, h3, hRest⟩, hLo, hHi => by
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., by omega, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := sokPartition_mem_of_lt hRest (by omega) hHi
      exact ⟨r, sd, c, List.mem_cons_of_mem _ hm, hL, hU⟩

private theorem forIn_except_guard_list {α : Type} (p : α → Bool) (msg : α → String) :
    ∀ (xs : List α),
      forIn xs () (fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield ())) = .ok () →
      ∀ x ∈ xs, p x = true
  | [], _, _, hm => by cases hm
  | x :: rest, hOk, y, hm => by
    simp only [List.forIn_cons] at hOk
    obtain ⟨step, hStep, hRest⟩ := except_bind_ok_dag hOk
    obtain ⟨_, hP, hPure⟩ := except_bind_ok_dag hStep
    cases hPure
    dsimp only at hRest
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact guardOk_ok_dag hP
    · exact forIn_except_guard_list p msg rest hRest y hm'

private theorem shiftBiasWordsList?_props {sh : UInt16} :
    ∀ {ws us : List UInt16}, shiftBiasWordsList? sh ws = some us →
      us.length = ws.length ∧
      ∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = us[i]?
  | [], _, h => by cases h; exact ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, us, h => by
    unfold shiftBiasWordsList? at h
    cases hw : shiftBiasWord? sh w with
    | none => simp [hw] at h
    | some u =>
      cases hws : shiftBiasWordsList? sh ws with
      | none => simp [hw, hws] at h
      | some us' =>
        simp only [hw, hws, Option.some.injEq] at h; subst h
        have ⟨hlen, hget⟩ := shiftBiasWordsList?_props hws
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hw
        | succ i' => exact hget i' (by simpa using hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i)
  | [], _, _ => ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, f, hall => by
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (by simp)
    obtain ⟨us', hws, hlen, hget⟩ := shiftBiasWordsList?_of_forall (ws := ws) (f := fun j => f (j + 1))
      fun j hj => hall (j + 1) (by simpa using hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; simp [h0, hws], by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hget i' (by simpa using hi)

private theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout)
    (hBound : cOff + dc ≤ cout) :
    ∃ sliceEffBias?,
      effectiveConvBias? dc (bias?.map fun b => b.extract cOff (cOff + dc)) act = some sliceEffBias? ∧
      ∀ ch, ch < dc →
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ch 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (cOff + ch) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    simp only [hSh, Option.some.injEq] at hEff ⊢
    subst hEff
    refine ⟨bias?.map fun b => b.extract cOff (cOff + dc), rfl, fun ch hch => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      have hBSz' := hBSz b hbi
      exact array_extract_getD b cOff (cOff + dc) ch 0x0000 (by omega) (by omega)
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with
    | false => simp [hFin] at hEff
    | true =>
      simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hbi : bias? with
      | none =>
        simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢
        subst hEff
        refine ⟨some (Array.replicate dc sh), rfl, fun ch hch => ?_⟩
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch,
          show cOff + ch < cout by omega, ↓reduceIte]
      | some b =>
        have hBSz' := hBSz b hbi
        simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
        cases hList : shiftBiasWordsList? sh b.toList with
        | none => simp [hList] at hEff
        | some fullUs =>
          simp only [hList, Option.map_some, Option.some.injEq] at hEff
          subst hEff
          have ⟨hFullLen, hFullGet⟩ := shiftBiasWordsList?_props hList
          let bSlice := b.extract cOff (cOff + dc)
          have hSliceSz : bSlice.size = dc := by
            dsimp only [bSlice]; rw [Array.size_extract]; omega
          have hSliceLen : bSlice.toList.length = dc := by simpa using hSliceSz
          have hSliceAll : ∀ i (hi : i < bSlice.toList.length),
              shiftBiasWord? sh bSlice.toList[i] = some (fullUs[cOff + i]'(by
                rw [hFullLen, Array.length_toList]; omega)) := by
            intro i hi
            have hiDc : i < dc := by omega
            have hElem : bSlice.toList[i] = b.toList[cOff + i]'(by rw [Array.length_toList]; omega) := by
              have h1 := array_extract_getD b cOff (cOff + dc) i 0x0000 (by omega) (by omega)
              change bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 at h1
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < bSlice.size),
                Array.getElem?_eq_getElem (by omega : cOff + i < b.size), Option.getD_some] at h1
              exact h1
            rw [hElem]
            have hlt : cOff + i < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
            have hfg := hFullGet (cOff + i) (by rw [Array.length_toList]; omega)
            rw [List.getElem?_eq_getElem hlt] at hfg
            exact hfg
          obtain ⟨sliceUs, hSliceList, hSliceUsLen, hSliceUsGet⟩ :=
            shiftBiasWordsList?_of_forall (ws := bSlice.toList)
              (f := fun i => fullUs.getD (cOff + i) 0x0000) fun i hi => by
                have hlt : cOff + i < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
                simpa [List.getD_eq_getElem?_getD, hlt] using hSliceAll i hi
          have hSliceBne : (bSlice.size != dc) = false := by simp [hSliceSz]
          simp only [bSlice] at hSliceBne hSliceList
          simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
          refine ⟨some sliceUs.toArray, rfl, fun ch hch => ?_⟩
          have h2l : cOff + ch < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            hSliceUsGet ch (by omega), Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]

private theorem collectSokConvSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {effBias? : Option (Array UInt16)}
    {srcReg : MemRegion} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (_hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2) (hActV : act.Valid)
    (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hWSz : weights.size = outDims.c * inDims.c * (kh * kw))
    (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col =>
      act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
        readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)}
      {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT acc →
      SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
        weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf =
        .ok (slices, nextTaskId, remTasks) →
      ∃ tsConsumed stFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        SokSlicesMatch stFinal outDims fullOutT slices ∧
        SokPartition 0 outDims.c slices ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro taps readIn weightAt biasAt fullOutT tasks
  induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal
      split at hVal
      · rename_i hDone
        simp only [Except.ok.injEq, Prod.mk.injEq] at hVal
        rcases hVal with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
        refine ⟨[], st, rfl, rfl, rfl, hInv, ?_, hDone.1 ▸ hPart, rfl, fun _ => rfl⟩
        intro r sd c0 hm
        exact hAccM r sd c0 (List.mem_reverse.mp hm)
      · cases hVal
    · simp only [hGe, ↓reduceIte] at hVal; cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal
      split at hVal
      · rename_i hDone
        simp only [Except.ok.injEq, Prod.mk.injEq] at hVal
        rcases hVal with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
        refine ⟨[], st, rfl, rfl, rfl, hInv, ?_, hDone.1 ▸ hPart, rfl, fun _ => rfl⟩
        intro r sd c0 hm
        exact hAccM r sd c0 (List.mem_reverse.mp hm)
      · cases hVal
    · simp only [hGe, ↓reduceIte] at hVal
      obtain ⟨_, hNodupB, hVal1⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hCls, hVal2⟩ := except_bind_ok_dag hVal1; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨⟨_, _, _, dc, _, _⟩, _, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
      obtain ⟨_, hDcOk, hVal4⟩ := except_bind_ok_dag hVal3
      have hDcOk := guardOk_ok_dag hDcOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk
      rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨⟨dst, stages⟩, hConv, hVal5⟩ := except_bind_ok_dag hVal4; dsimp only at hVal5
      let sliceOutDims : TensorDims := { outDims with c := dc }
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨_, hDisjAll, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStageAll, hRecVal⟩ := except_bind_ok_dag hVal7
      -- Recover `RegionMatches st srcReg inDims t` from `hSrcInBase` and `hInv`
      rcases hSrcInBase with ⟨inId, srcNorm, hSrcMem, hSrcLu⟩
      have ⟨_, t', ht'Lu, hSrcM', _⟩ := hInv.2 inId srcReg inDims srcNorm hSrcMem
      have htEq : t' = t := by
        rw [hSrcLu] at ht'Lu
        have hInj := Option.some.inj ht'Lu
        exact eq_of_heq (Sigma.mk.inj hInj).2.symm
      subst htEq
      -- Apply `validateDagNeConv_sound` to this SOK slice
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ :=
        effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := sliceOutDims)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV hSliceEff hInv.1 hSrcM' hConv
      have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStepNeConv
      -- Prove the slice tensor matches `fullOutT` on channels `[cOff, cOff + dc)`
      have hSliceTensorEq :
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            act.eval (evalNeConvPixel inDims.h inDims.w (if false then 1 else inDims.c) kh kw sy sx pt pl false
              readIn
              (fun oc ci tp => (weights.extract (cOff * inDims.c * taps) ((cOff + dc) * inDims.c * taps)).getD
                ((oc * (if false then 1 else inDims.c) + ci) * taps + tp) 0x0000)
              (fun oc => match (generalizing := false) sliceEffBias? with
                | none => 0x0000
                | some b => b.getD oc 0x0000)
              ch.val row.val col.val)) =
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩
              ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        funext ch row col
        have hChLt : ch.val < dc := ch.isLt
        dsimp only [fullOutT]
        apply congrArg act.eval
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hShift :
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn (fun oc ci tp => weightAt (cOff + oc) ci tp) (fun oc => biasAt (cOff + oc))
              ch.val row.val col.val =
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn weightAt biasAt (cOff + ch.val) row.val col.val := rfl
        rw [← hShift]
        apply evalNeConvPixel_congr
        · exact hSliceChEq ch.val hChLt
        · intro ci hci tp htp x
          have hHiW : (cOff + dc) * inDims.c * taps ≤ weights.size := by
            rw [hWSz]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDcBound)
          have hSubW : (cOff + dc) * inDims.c * taps - cOff * inDims.c * taps = dc * inDims.c * taps := by
            have h1 : (cOff + dc) * inDims.c * taps = cOff * inDims.c * taps + dc * inDims.c * taps := by
              rw [Nat.add_mul, Nat.add_mul]
            omega
          have hIdxLt : (ch.val * inDims.c + ci) * taps + tp < dc * inDims.c * taps := by
            have h1 : ch.val * inDims.c + ci < dc * inDims.c := by
              have h2 : (ch.val + 1) * inDims.c ≤ dc * inDims.c :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
            have h3 : (ch.val * inDims.c + ci + 1) * taps ≤ dc * inDims.c * taps :=
              Nat.mul_le_mul_right _ h1
            rw [Nat.add_mul, Nat.one_mul] at h3; omega
          have hOffEq : cOff * inDims.c * taps + ((ch.val * inDims.c + ci) * taps + tp) =
              ((cOff + ch.val) * inDims.c + ci) * taps + tp := by
            simp only [Nat.add_mul]; omega
          dsimp only [weightAt]
          rw [array_extract_getD weights (cOff * inDims.c * taps) ((cOff + dc) * inDims.c * taps)
                ((ch.val * inDims.c + ci) * taps + tp) 0x0000 hHiW (by omega), hOffEq]
        · intro _ _; exact Iff.rfl
        · intro _ _; exact Iff.rfl
        · intro _ _ _ _ _ _; rfl
      rw [hSliceTensorEq] at hDstM1
      -- Preserve `LiveStateMatch` on `baseLoc`
      have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        have hInAll : (vk, rk, dk, nk) ∈ sliceLoc ++ baseLoc := List.mem_append_right _ hmk
        exact ⟨hrv, tk, htk,
          hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hInAll)
            (checkStageDisjointAll_elim hStageAll vk rk dk nk hInAll), hrn⟩
      -- Preserve `SokSlicesMatch` on `(dst, sliceOutDims, cOff) :: acc`
      have hAccM1 : SokSlicesMatch st1 outDims fullOutT ((dst, sliceOutDims, cOff) :: acc) := by
        intro r sd c0 hm
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          exact ⟨rfl, rfl, hDcPos, hDcBound, hDstV, hDstM1⟩
        · obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hAccM r sd c0 hm'
          have hInAll : (0, r, sd, true) ∈ sliceLoc ++ baseLoc :=
            List.mem_append_left _ (hSliceLoc r sd c0 hm')
          exact ⟨hsh, hsw, hsc, hsb, hrv,
            hFrame1 r sd _ hrv hrm (checkDisjointAll_elim hDisjAll 0 r sd true hInAll)
              (checkStageDisjointAll_elim hStageAll 0 r sd true hInAll)⟩
      have hPart1 : SokPartition 0 (cOff + dc) ((dst, sliceOutDims, cOff) :: acc).reverse := by
        rw [List.reverse_cons]
        exact sokPartition_snoc hPart hDcPos rfl
      have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, sliceOutDims, cOff) :: acc →
          (0, r, sd, true) ∈ (0, dst, sliceOutDims, true) :: sliceLoc := by
        intro r sd c0 hm
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
      obtain ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩ :=
        ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal
      refine ⟨task :: tsRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1,
        fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem checkSokZeroCopy_sound
    {st : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {taskId : Nat} {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 rest =>
    rcases s0 with ⟨dst0, d0, c0⟩
    obtain ⟨_, hc0, hVal1⟩ := except_bind_ok_dag hVal; have hc0 : c0 = 0 := beq_iff_eq.mp (guardOk_ok_dag hc0)
    subst hc0
    obtain ⟨_, hLay0, hVal2⟩ := except_bind_ok_dag hVal1; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
    obtain ⟨_, _, hVal3⟩ := except_bind_ok_dag hVal2
    obtain ⟨_, hEq0, hVal4⟩ := except_bind_ok_dag hVal3; have hEq0 := guardOk_ok_dag hEq0
    obtain ⟨_, hFor, hPure⟩ := except_bind_ok_dag hVal4
    simp only [pure, Except.pure, Except.ok.injEq] at hPure
    subst hPure
    have hAllRest : ∀ s ∈ rest,
        memRegionEquiv s.2.1 s.1 {
          target := dst0.target
          port := {
            layout := .chw
            base := dst0.port.base + s.2.2 * surfPlane outDims
            chanStride := surfPlane outDims
            rowStride := surfRow outDims
          }
        } = true := by
      intro s hs
      exact forIn_except_guard_list
        (fun x : MemRegion × TensorDims × Nat =>
          memRegionEquiv x.2.1 x.1 {
            target := dst0.target
            port := {
              layout := .chw
              base := dst0.port.base + x.2.2 * surfPlane outDims
              chanStride := surfPlane outDims
              rowStride := surfRow outDims
            }
          })
        (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch")
        rest hFor s hs
    obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
    have hBase64 : dst0.port.base % 64 = 0 := by
      have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
    have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
    have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
    refine ⟨⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩,
      ⟨buf, hRead0, fun ch row col => ?_⟩⟩
    obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
    obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
    have hEqJ : memRegionEquiv sd r {
        target := dst0.target
        port := {
          layout := .chw
          base := dst0.port.base + cJ * surfPlane outDims
          chanStride := surfPlane outDims
          rowStride := surfRow outDims
        }
      } = true := by
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; simpa using hEq0
      · exact hAllRest (r, sd, cJ) hm'
    have hSliceM' := memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM
    rcases hSliceM' with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead0)
    subst hBufEq
    have hOffEq :
        (MemPort.mk .chw dst0.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val row.val col.val =
        (MemPort.mk .chw (dst0.port.base + cJ * surfPlane outDims)
          (surfPlane outDims) (surfRow outDims)).offset (ch.val - cJ) row.val col.val := by
      simp only [MemPort.offset]
      have hmul : cJ * surfPlane outDims + (ch.val - cJ) * surfPlane outDims = ch.val * surfPlane outDims := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hcLo]
      omega
    rw [hOffEq]
    have h1 := hElem' ⟨ch.val - cJ, by omega⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
    have hChEq : (⟨cJ + (ch.val - cJ), by omega⟩ : Fin outDims.c) = ch := by
      apply Fin.ext; dsimp only; omega
    simpa [hChEq] using h1

private theorem validateSokMatCopiesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hNotL2 : parentTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {taskId cOff nextTaskId : Nat}
      {slices : List (MemRegion × TensorDims × Nat)}
      {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT slices →
      SokPartition cOff outDims.c slices →
      st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase
        taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val row.val col.val / 2) none =
            some (fullOutT ch row col)) ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], tasks, remTasks, st, buf0, hInv, _, hPart, hRead0, hPrev, hVal => by
    cases hVal
    dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0,
      fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, (srcReg, d, c0) :: restSlices, task :: restTasks, remTasks, st, buf0,
      hInv, hSlicesM, ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩, hRead0, hPrev, hVal => by
    subst hc0Eq
    unfold validateSokMatCopiesRest at hVal
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal1⟩ := except_bind_ok_dag hVal; dsimp only at hVal1
    obtain ⟨hNoOutF, hVal2⟩ := guardForbidOutputSurf_ok hVal1
    obtain ⟨_, hDstEq, hVal3⟩ := except_bind_ok_dag hVal2; have hDstEq := guardOk_ok_dag hDstEq
    obtain ⟨_, hDisjAll, hVal4⟩ := except_bind_ok_dag hVal3
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal4
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    have hSliceNorm : TensorNormed d (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hdh ▸ row.isLt⟩ ⟨col.val, hdw ▸ col.isLt⟩) :=
      fun ch row col => hFullNorm _ _ _
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ hSliceNorm hInv.1 hSrcM hViewCopy
    have hDstM1' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1
    rcases hDstM1' with ⟨buf1, hRead1, hElem1⟩
    let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
    have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
      refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      have hInAll : (vk, rk, dk, nk) ∈ unreadLoc ++ baseLoc := List.mem_append_right _ hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hInAll)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hInAll), hrn⟩
    have hSlicesM1 : SokSlicesMatch st1 outDims fullOutT restSlices := by
      intro r sd cJ hm
      obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)
      have hInUnread : (0, r, sd, true) ∈ unreadLoc :=
        List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩
      have hInAll : (0, r, sd, true) ∈ unreadLoc ++ baseLoc := List.mem_append_left _ hInUnread
      exact ⟨hsh, hsw, hsc, hsb, hrv,
        hFrame1 r sd _ hrv hrm (checkDisjointAll_elim hDisjAll 0 r sd true hInAll)
          (checkStageDisjointAll_elim hStageAll 0 r sd true hInAll)⟩
    have hPrev1 : ∀ ch' (hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c)
        (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col) := by
      intro ch' hch' hcLt row col
      by_cases hlt : ch' < c0
      · have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
        have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
        have hDstBaseEq : dst.port.base = parentBase + c0 * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
        have hBase64 : parentBase % 64 = 0 := by
          have h1 : dst.port.base % 64 = 0 := by
            have := hDstV.2.2.2; unfold memPortStridesOk at this
            rw [(memRegionEquiv_elim hDstEq).2.1] at this; exact this.1
          have h2 : (c0 * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
          omega
        let sliceReg : MemRegion := {
          target := parentTgt
          port := { layout := .chw, base := parentBase + ch' * surfPlane outDims,
                    chanStride := surfPlane outDims, rowStride := surfRow outDims }
        }
        have hSliceBase64 : (parentBase + ch' * surfPlane outDims) % 64 = 0 := by
          have h2 : (ch' * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
          omega
        let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
        have hSliceV : RegionValid sliceReg sliceD :=
          ⟨by dsimp only [sliceD]; omega, hOutPos.2.1, hOutPos.2.2,
            ⟨hSliceBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
        let sliceT : Tensor UInt16 sliceD := fun _ r' col' => fullOutT ⟨ch', hcLt⟩ r' col'
        have hSliceM : RegionMatches st sliceReg sliceD sliceT := by
          refine ⟨buf0, hRead0, fun ch0 r' col' => ?_⟩
          have h0 : ch0.val = 0 := by have := ch0.isLt; dsimp only [sliceD] at this; omega
          have hOff : sliceReg.port.offset ch0.val r'.val col'.val =
              (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' r'.val col'.val := by
            simp only [sliceReg, MemPort.offset, h0, Nat.zero_mul, Nat.add_zero]
          rw [hOff]; exact hPrev ch' hlt hcLt r' col'
        have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
          unfold regionDisjointFromWrite
          have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
            unfold MemPort.extent
            simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            have hrowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
            have h1 : 2 * outDims.w + (outDims.h - 1) * surfRow outDims ≤ outDims.h * surfRow outDims := by
              have hhh : outDims.h * surfRow outDims = surfRow outDims + (outDims.h - 1) * surfRow outDims := by
                cases hh : outDims.h with
                | zero => omega
                | succ h' => simp [Nat.succ_mul, Nat.add_comm]
              omega
            exact alignUp64_le_of_le_dvd h1 hp64
          have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
            rw [hDstBaseEq]
            have hstep : (ch' + 1) * surfPlane outDims ≤ c0 * surfPlane outDims :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at hstep
            have hBaseEq : sliceReg.port.base = parentBase + ch' * surfPlane outDims := rfl
            rw [hBaseEq]; omega
          split
          · rfl
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hHiLe
        have hSliceM1 := hFrame1 sliceReg sliceD sliceT hSliceV hSliceM hSliceDisj
          (fun hL2 => absurd hL2 hNotL2)
        rcases hSliceM1 with ⟨buf1', hRead1', hElem1'⟩
        have hEqBuf : buf1' = buf1 := Except.ok.inj (hRead1'.symm.trans hRead1)
        subst hEqBuf
        have hOff : sliceReg.port.offset 0 row.val col.val =
            (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val := by
          simp only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero]
        dsimp only; rw [← hOff]
        exact hElem1' ⟨0, by dsimp only [sliceD]; omega⟩ row col
      · have hOffEq : (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset
              ch' row.val col.val =
            (MemPort.mk .chw (parentBase + c0 * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset (ch' - c0) row.val col.val := by
          simp only [MemPort.offset]
          have hmul : c0 * surfPlane outDims + (ch' - c0) * surfPlane outDims = ch' * surfPlane outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        dsimp only; rw [hOffEq]
        have h1 := hElem1 ⟨ch' - c0, by omega⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        have hChEq : (⟨c0 + (ch' - c0), by omega⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ := by
          apply Fin.ext; dsimp only; omega
        simpa [hChEq] using h1
    obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
        hInF, hOutF⟩ :=
      validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by simp [hTasksRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, hElemF, hInF.trans hOutPres1.1,
      fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem validateSokMatCopies_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {slices : List (MemRegion × TensorDims × Nat)}
    {taskId nextTaskId : Nat} {tasks remTasks : List DecodedTask}
    {st : ProgState} {parentReg : MemRegion} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT)
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : validateSokMatCopies info out0 baseLoc outDims slices taskId tasks forbidOutputSurf =
      .ok (parentReg, nextTaskId, remTasks)) :
    RegionValid parentReg outDims ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv baseLoc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  unfold validateSokMatCopies at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨srcReg0, d0, c0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      obtain ⟨_, hc0, hVal1⟩ := except_bind_ok_dag hVal; have hc0 : c0 = 0 := beq_iff_eq.mp (guardOk_ok_dag hc0)
      subst hc0
      obtain ⟨⟨dst0, stages0⟩, hView0, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
      obtain ⟨hNoOutF, hVal3⟩ := guardForbidOutputSurf_ok hVal2
      obtain ⟨_, hLay0, hVal4⟩ := except_bind_ok_dag hVal3; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
      obtain ⟨_, hNotL2B, hVal5⟩ := except_bind_ok_dag hVal4; have hNotL2B := guardOk_ok_dag hNotL2B
      have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
      obtain ⟨_, hDst0Eq, hVal6⟩ := except_bind_ok_dag hVal5; have hDst0Eq := guardOk_ok_dag hDst0Eq
      obtain ⟨_, hDisj0, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStage0, hVal8⟩ := except_bind_ok_dag hVal7
      obtain ⟨⟨nextTaskId', remTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hVal8
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
      obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
      have hSlice0Norm : TensorNormed d0 (fun ch row col =>
          fullOutT ⟨0 + ch.val, by have := ch.isLt; omega⟩
            ⟨row.val, hd0h ▸ row.isLt⟩ ⟨col.val, hd0w ▸ col.isLt⟩) :=
        fun ch row col => hFullNorm _ _ _
      obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
        validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
          ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ hSlice0Norm hInv.1 hSrcM0 hView0
      have hDstM0' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0
      rcases hDstM0' with ⟨buf1, hRead1, hElem0⟩
      let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
      have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        have hInAll : (vk, rk, dk, nk) ∈ unreadLoc ++ baseLoc := List.mem_append_right _ hmk
        exact ⟨hrv, tk, htk,
          hFrame0 rk dk tk hrv hrm (checkDisjointAll_elim hDisj0 vk rk dk nk hInAll)
            (checkStageDisjointAll_elim hStage0 vk rk dk nk hInAll), hrn⟩
      have hSlicesM1 : SokSlicesMatch st1 outDims fullOutT restSlices := by
        intro r sd cJ hm
        obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)
        have hInUnread : (0, r, sd, true) ∈ unreadLoc := List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩
        have hInAll : (0, r, sd, true) ∈ unreadLoc ++ baseLoc := List.mem_append_left _ hInUnread
        exact ⟨hsh, hsw, hsc, hsb, hrv,
          hFrame0 r sd _ hrv hrm (checkDisjointAll_elim hDisj0 0 r sd true hInAll)
            (checkStageDisjointAll_elim hStage0 0 r sd true hInAll)⟩
      have hPrev0 : ∀ ch' (hch' : ch' < 0 + d0.c) (hcLt : ch' < outDims.c)
          (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf1.getD (parentPort.offset ch' row.val col.val / 2) none =
            some (fullOutT ⟨ch', hcLt⟩ row col) := by
        intro ch' hch' hcLt row col
        have h1 := hElem0 ⟨ch', by omega⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩
        simpa using h1
      obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
          hInF, hOutF⟩ :=
        validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev0 hRestMat
      have hBase64 : dst0.port.base % 64 = 0 := by
        have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
      have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      have hParentV : RegionValid parentReg outDims := by
        rw [← hParentEq]
        exact ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
      refine ⟨hParentV, task0 :: tsConsumedRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, ?_, hInF.trans hOutPres0.1,
        fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩
      rw [← hParentEq]
      exact ⟨bufF, hReadF, hElemF⟩

/-- General continuation-passing soundness of `validateDagStepsWithCont` (supporting zero-copy and
    materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split dense `.neConv`, and
    `forbidOutputSurf` preservation of `stFinal.outputs = st.outputs`). -/
theorem validateDagStepsWithCont_sound {α : Type}
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
    {forbidOutputSurf : Bool} :
    ∀ {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
        finish nextTaskId remTasks locFinal = .ok res ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | _, taskId, _, _, vEnv, [], tasks, loc, st, _, _, _, hInv, hVal => by
    unfold validateDagStepsWithCont at hVal
    exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, hVal, rfl, fun _ => rfl⟩
  | nodeIdx, taskId, sEnv, sEnvOut, vEnv, nd :: nds, tasks, loc, st, res,
      ⟨hndV, hrestV⟩, hDom, hInv, hVal => by
    have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
        (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
        (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
      unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]
    cases nd with
    | cSlice inId outId inDims outDims cStart =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      unfold validateDagStepsWithCont at hVal
      dsimp only at hVal
      split at hVal
      · rename_i rMat hMat
        cases hVal
        obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hMat1⟩ := except_bind_ok_dag hMat; dsimp only at hMat1
        obtain ⟨_, hNormOk, hMat2⟩ := except_bind_ok_dag hMat1; have hNormOk := guardOk_ok_dag hNormOk
        cases tasks with
        | nil => cases hMat2
        | cons task restTasks =>
          obtain ⟨⟨dst, stages⟩, hViewCopy, hMat3⟩ := except_bind_ok_dag hMat2; dsimp only at hMat3
          obtain ⟨hNoOutF, hMat4⟩ := guardForbidOutputSurf_ok hMat3
          obtain ⟨_, hDisjAll, hMat5⟩ := except_bind_ok_dag hMat4
          obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hMat5
          obtain ⟨_, t, htLookup, hSubM, hSubN⟩ :=
            validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
          let outT : Tensor UInt16 outDims := fun ch r col =>
            t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
          have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
              some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
            have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
              ⟨rfl, hH, hW, hCB⟩
            dsimp only [evalDagNode]; rw [htLookup]; dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
          obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ :=
            validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
              ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
          have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true)
            hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEval1, hEvRest],
            by simp [Machine.runTasksFrom, hStep1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hOutPres1.1,
            fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩
      · obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hRestVal⟩ := except_bind_ok_dag hVal; dsimp only at hRestVal
        obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ :=
          validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
        let outT : Tensor UInt16 outDims := fun ch r col =>
          t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
        have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
            some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
          have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
            ⟨rfl, hH, hW, hCB⟩
          dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hInv' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
            ((outId, subReg, outDims, srcNorm) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st := by
          refine ⟨hInv.1, fun v reg d normed hm => ?_⟩
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq; exact ⟨hSubV, outT, by simp [lookupDagVal], hSubM, hSubN⟩
          · have hmLoc := (List.mem_filter.mp hm').1
            have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
            have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
            exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
        exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
          by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
    | cConcat inIds outId inDims outDims =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hGe2, hLenEq, hAllZip, hSumC⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        have hi' : i < (inIds.zip inDims).length := by rw [List.length_zip]; omega
        have hmem : (inIds[i]'(by omega), inDims[i]) ∈ inIds.zip inDims := by
          have : (inIds.zip inDims)[i]'hi' = (inIds[i]'(by omega), inDims[i]) := List.getElem_zip
          rw [← this]; exact List.getElem_mem hi'
        exact (hAllZip _ hmem).2
      unfold validateDagStepsWithCont at hVal
      dsimp only at hVal
      split at hVal
      · rename_i rZc hZc
        cases hVal
        obtain ⟨⟨parentReg, allNorm⟩, hZcVal, hRestVal⟩ := except_bind_ok_dag hZc; dsimp only at hRestVal
        unfold validateDagZeroCopyCConcat at hZcVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hZcVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hZcVal
          | cons d0 ds =>
            simp only [hInIds, hInDims] at hZcVal
            obtain ⟨⟨reg0, d0', norm0⟩, hLoc0, hZc1⟩ := except_bind_ok_dag hZcVal
            have hLoc0 := requireSome_ok_dag hLoc0; dsimp only at hZc1
            obtain ⟨_, hD0Eq, hZc2⟩ := except_bind_ok_dag hZc1
            have hD0Eq : d0' = d0 := of_decide_eq_true (guardOk_ok_dag hD0Eq)
            rcases hD0Eq.symm with rfl
            obtain ⟨_, hLay0, hZc3⟩ := except_bind_ok_dag hZc2; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
            obtain ⟨_, _, hZc4⟩ := except_bind_ok_dag hZc3
            obtain ⟨allNorm', hSlices, hPure⟩ := except_bind_ok_dag hZc4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
            rcases hPure with ⟨hParentEq, rfl⟩
            have ⟨hReg0V, _, _, ⟨buf, hRead0, _⟩, _⟩ := hInv.2 v0 reg0 d0 norm0 (lookupLoc_mem hLoc0)
            have hBase64 : reg0.port.base % 64 = 0 := by
              have := hReg0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
            have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
            have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
            have hParentV : RegionValid parentReg outDims := by
              rw [← hParentEq]
              exact ⟨hc0, hh0, hw0, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
            obtain ⟨ts, hTsLookup, hElems⟩ :=
              checkZeroCopyCConcatSlices_sound hInv hRead0
                (by simpa [hInIds, hInDims] using hLenEq)
                (by simpa [hInDims] using hAllD) hSlices
            let outT : Tensor UInt16 outDims := fun ch r col =>
              evalConcatPixel outDims.h outDims.w ts ch.val r col
            have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
              simp only [evalDagNode, hTsLookup]; rfl
            have hSumC' : cConcatSumC (d0 :: ds) = outDims.c := by simpa [hInDims] using hSumC
            have hParentM : RegionMatches st parentReg outDims outT := by
              rw [← hParentEq]
              refine ⟨buf, hRead0, fun ch r col => ?_⟩
              have hchSum : ch.val < cConcatSumC (d0 :: ds) := by rw [hSumC']; exact ch.isLt
              have ⟨hE, _⟩ := hElems ch.val hchSum r col
              simpa [Nat.zero_add] using hE
            have hParentN : allNorm' = true → TensorNormed outDims outT := fun hAN ch r col => by
              have hchSum : ch.val < cConcatSumC (d0 :: ds) := by rw [hSumC']; exact ch.isLt
              exact (hElems ch.val hchSum r col).2 hAN
            have hInv' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
                ((outId, parentReg, outDims, allNorm') :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st := by
              refine ⟨hInv.1, fun v reg d normed hm => ?_⟩
              rcases List.mem_cons.mp hm with heq | hm'
              · cases heq; exact ⟨hParentV, outT, by simp [lookupDagVal], hParentM, hParentN⟩
              · have hmLoc := (List.mem_filter.mp hm').1
                have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
                have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
                exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
            obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
            exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
              by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
      · obtain ⟨⟨parentReg, nextTaskId0, restTasks0⟩, hMatVal, hValAfterMat⟩ := except_bind_ok_dag hVal
        dsimp only at hValAfterMat
        obtain ⟨hNoOutParent, hRestVal⟩ := guardForbidOutputSurf_ok hValAfterMat
        unfold validateDagMatCConcat at hMatVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hMatVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hMatVal
          | cons d0 ds =>
            cases tasks with
            | nil => simp [hInIds, hInDims] at hMatVal
            | cons task0 tasks0 =>
              simp only [hInIds, hInDims] at hMatVal
              obtain ⟨⟨srcReg0, srcD0, srcNorm0⟩, hLoc0, hM1⟩ := except_bind_ok_dag hMatVal
              have hLoc0 := requireSome_ok_dag hLoc0; dsimp only at hM1
              obtain ⟨_, hD0Eq, hM2⟩ := except_bind_ok_dag hM1
              have hD0Eq : srcD0 = d0 := of_decide_eq_true (guardOk_ok_dag hD0Eq)
              rcases hD0Eq.symm with rfl
              obtain ⟨_, hNorm0Ok, hM3⟩ := except_bind_ok_dag hM2; have hNorm0Ok := guardOk_ok_dag hNorm0Ok
              obtain ⟨⟨dst0, stages0⟩, hView0, hM4⟩ := except_bind_ok_dag hM3; dsimp only at hM4
              obtain ⟨_, hLay0, hM5⟩ := except_bind_ok_dag hM4; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
              obtain ⟨_, hNotL2B, hM6⟩ := except_bind_ok_dag hM5; have hNotL2B := guardOk_ok_dag hNotL2B
              have hNotL2 : dst0.target ≠ .l2 := by
                intro hEq; rw [hEq] at hNotL2B; cases hNotL2B
              obtain ⟨_, hDst0Eq, hM7⟩ := except_bind_ok_dag hM6; have hDst0Eq := guardOk_ok_dag hDst0Eq
              obtain ⟨_, hDisj0, hM8⟩ := except_bind_ok_dag hM7
              obtain ⟨_, hStage0, hM9⟩ := except_bind_ok_dag hM8
              obtain ⟨⟨nextTaskId', restTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM9
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
              rcases hPure with ⟨hParentEq, rfl, rfl⟩
              have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp := by
                intro hF a sp; have := hNoOutParent hF a sp; rw [← hParentEq] at this; exact this
              have hAllD' : ∀ d ∈ d0 :: ds, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by
                simpa [hInDims] using hAllD
              have ⟨hcD0, hhD0, hwD0⟩ := hAllD' d0 (List.mem_cons_self ..)
              have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
              obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
                validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
                  ⟨hcD0, hhD0 ▸ hh0, hwD0 ▸ hw0⟩ (hSrcN0 hNorm0Ok) hInv.1 hSrcM0 hView0
              have hDstM0' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0
              rcases hDstM0' with ⟨buf1, hRead1, hElem0⟩
              have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
                refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
                have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
                exact ⟨hrv, tk, htk,
                  hFrame0 rk dk tk hrv hrm (checkDisjointAll_elim hDisj0 vk rk dk nk hmk)
                    (checkStageDisjointAll_elim hStage0 vk rk dk nk hmk), hrn⟩
              let prev0 : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
                if h : ch' < d0.c then
                  t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
                else 0x0000
              have hPrev0 : ∀ ch' < d0.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
                  buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims)
                    (surfRow outDims)).offset ch' r.val col.val / 2) none =
                    some (prev0 ch' r col) := fun ch' hch' r col => by
                simp only [prev0, hch', ↓reduceDIte]
                exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
              obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
                  hInvMid, hReadMid, hPrevMid, hRestMid, hInMid, hOutMid⟩ :=
                validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
                  hNotL2 ⟨hc0, hh0, hw0⟩
                  (by simpa [hInIds, hInDims] using hLenEq)
                  (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx))
                  hInv1 hRead1 hPrev0 hRestMat
              let tsAll := ⟨d0, t0⟩ :: tsRest
              have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
                unfold lookupDagConcatInputs
                rw [ht0Lookup, hTsRest]
                have hc : d0.h = outDims.h ∧ d0.w = outDims.w := ⟨hhD0, hwD0⟩
                simp [hc, tsAll]
              let outT : Tensor UInt16 outDims := fun ch r col =>
                evalConcatPixel outDims.h outDims.w tsAll ch.val r col
              have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                  some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
                simp only [evalDagNode, hTsAll]; rfl
              have hBase64 : dst0.port.base % 64 = 0 := by
                have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
              have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
              have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
              have hParentV : RegionValid parentReg outDims := by
                rw [← hParentEq]
                exact ⟨hc0, hh0, hw0, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
              have hSumC' : d0.c + cConcatSumC ds = outDims.c := by
                simpa [hInDims, cConcatSumC] using hSumC
              have hParentM : RegionMatches stMid parentReg outDims outT := by
                rw [← hParentEq]
                refine ⟨bufMid, hReadMid, fun ch r col => ?_⟩
                by_cases hlt : ch.val < d0.c
                · have hEvalEq : outT ch r col =
                      t0 ⟨ch.val, hlt⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩ := by
                    dsimp only [outT, tsAll]; unfold evalConcatPixel
                    have hc : ch.val < d0.c ∧ outDims.h = d0.h ∧ outDims.w = d0.w := ⟨hlt, hhD0.symm, hwD0.symm⟩
                    simp [hc]
                  rw [hEvalEq]
                  have h1 := hPrevMid ch.val hlt r col
                  simpa [prev0, hlt] using h1
                · have hEvalEq : outT ch r col =
                      evalConcatPixel outDims.h outDims.w tsRest (ch.val - d0.c) r col := by
                    have hc : ¬(ch.val < d0.c ∧ d0.h = outDims.h ∧ d0.w = outDims.w) := fun h => hlt h.1
                    change (if h : ch.val < d0.c ∧ d0.h = outDims.h ∧ d0.w = outDims.w then
                      t0 ⟨ch.val, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
                      else evalConcatPixel outDims.h outDims.w tsRest (ch.val - d0.c) r col) = _
                    rw [dite_eq_right_of_eq_false (eq_false hc)]
                  rw [hEvalEq]
                  have hIdx : d0.c + (ch.val - d0.c) = ch.val := by omega
                  have h1 := hRestMid (ch.val - d0.c) (by omega) r col
                  simpa [hIdx] using h1
              have hOutNorm : TensorNormed outDims outT := by
                have hRestNorm : ∀ {tid cO nt : Nat} {is : List ValueId} {ds' : List TensorDims}
                    {tsIn tsR : List DecodedTask} {tsVals : List ((d : TensorDims) × Tensor UInt16 d)},
                    validateDagMatCConcatRest info out0 loc outDims dst0.target dst0.port.base tid cO is ds' tsIn =
                      .ok (nt, tsR) →
                    lookupDagConcatInputs vEnv outDims.h outDims.w is ds' = some tsVals →
                    ∀ ch r col, neNorm (evalConcatPixel outDims.h outDims.w tsVals ch r col) =
                      evalConcatPixel outDims.h outDims.w tsVals ch r col := by
                  intro tid cO nt is
                  induction is generalizing tid cO nt with
                  | nil =>
                    intro ds' tsIn tsR tsVals hV hL ch r col
                    cases ds' with
                    | nil => cases hL; unfold evalConcatPixel; rfl
                    | cons _ _ => cases hV
                  | cons vi vis ih =>
                    intro ds' tsIn tsR tsVals hV hL ch r col
                    cases ds' with
                    | nil => cases hV
                    | cons di dis =>
                      cases tsIn with
                      | nil => cases hV
                      | cons ti tis =>
                        unfold validateDagMatCConcatRest at hV
                        obtain ⟨⟨ri, di', ni⟩, hli, hV1⟩ := except_bind_ok_dag hV
                        have hli := requireSome_ok_dag hli; dsimp only at hV1
                        obtain ⟨_, hdi, hV2⟩ := except_bind_ok_dag hV1
                        have hdiEq : di' = di := of_decide_eq_true (guardOk_ok_dag hdi); rcases hdiEq.symm with rfl
                        obtain ⟨_, hni, hV3⟩ := except_bind_ok_dag hV2; have hniOk := guardOk_ok_dag hni
                        obtain ⟨⟨_, _⟩, _, hV4⟩ := except_bind_ok_dag hV3
                        obtain ⟨_, _, hV5⟩ := except_bind_ok_dag hV4
                        obtain ⟨_, _, hV6⟩ := except_bind_ok_dag hV5
                        obtain ⟨_, _, hVRest⟩ := except_bind_ok_dag hV6
                        have ⟨_, tvi, htvi, _, hNvi⟩ := hInv.2 vi ri di ni (lookupLoc_mem hli)
                        unfold lookupDagConcatInputs at hL
                        rw [htvi] at hL
                        cases hLR : lookupDagConcatInputs vEnv outDims.h outDims.w vis dis with
                        | none => simp [hLR] at hL
                        | some tsRest' =>
                          simp only [hLR] at hL
                          split at hL
                          · cases hL
                            unfold evalConcatPixel
                            split
                            · exact hNvi hniOk _ _ _
                            · exact ih hVRest hLR _ r col
                          · cases hL
                intro ch r col
                dsimp only [outT, tsAll]; unfold evalConcatPixel
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hRestNorm hRestMat hTsRest _ r col
              have hInvMid' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) stMid := by
                refine ⟨hInvMid.1, fun v reg d normed hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, outT, by simp [lookupDagVal], hParentM, fun _ => hOutNorm⟩
                · have hmLoc := (List.mem_filter.mp hm').1
                  have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInvMid.2 v reg d normed hmLoc
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
                  exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInvMid' hRestVal
              refine ⟨vEnvF, stF, task0 :: (tsConsumedRest ++ tsAfter), remTasks, nextTaskIdF, locF,
                by simp [hTasksRest, hTasksAfter, List.append_assoc],
                by simp [hNextIdF, hNextIdMid]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans (hInMid.trans hOutPres0.1),
                fun hF => (hOutF hF).trans ((hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))⟩
              simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]
              rw [runTasksFrom_append_dag, hRunMid]
              simp only [bind, Except.bind]
              rw [← hNextIdMid]
              exact hRunRest
    | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
      cases isDw with
      | true =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
          obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
            validateDagStep_sound hndV hDom hInv hStepVal
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEv1, hEvRest],
            by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
      | false =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with
        | nil => cases hVal
        | cons task0 rest0 =>
          obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
          obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hVal2
            obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal2
            obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
              validateDagStep_sound hndV hDom hInv hStepVal
            obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
            exact ⟨vEnvF, stF, task0 :: tsRest, remTasks, nextTaskId, locF,
              by simp [hTasksR], by simp [hNextId]; omega,
              by simp [evalDagNodes, hEv1, hEvRest],
              by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
              hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2
            rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _,
              hSy, hSx, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
            cases hEff : effectiveConvBias? outDims.c bias? act with
            | none => simp [hEff] at hEffSome
            | some effBias? =>
            have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
            obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hVal3⟩ := except_bind_ok_dag hVal2
            have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hVal3
            obtain ⟨_, hDimsEq, hVal4⟩ := except_bind_ok_dag hVal3
            have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
            rcases hDimsEq.symm with rfl
            obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4
            dsimp only at hVal5
            have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
            let taps := kh * kw
            let readIn (ch y x : Nat) : UInt16 :=
              if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
              else 0x0000
            let weightAt (oc ci tp : Nat) : UInt16 :=
              weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
            let biasAt (oc : Nat) : UInt16 :=
              match (generalizing := false) effBias? with
              | none => 0x0000
              | some b => b.getD oc 0x0000
            let fullOutT : Tensor UInt16 outDims := fun ch row col =>
              act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
                readIn weightAt biasAt ch.val row.val col.val)
            have hEval1 : evalDagNode vEnv
                (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act) =
                some ((outId, ⟨outDims, fullOutT⟩) :: vEnv) := by
              simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl
            have hFullNorm : TensorNormed outDims fullOutT :=
              fun ch row col => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)
            have hWSz' : weights.size = outDims.c * inDims.c * (kh * kw) := by simpa using hWSz
            obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart,
                hInConv, hOutConv⟩ :=
              collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
                hWSz' hBSz ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
                (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
                (fun _ _ _ hm => by cases hm) hCollect
            let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
            have hInvPruned : LiveStateMatch out0 vEnv pruned stConv :=
              ⟨hInvConv.1, fun v r d n hm => hInvConv.2 v r d n (List.mem_filter.mp hm).1⟩
            split at hVal5
            · -- Pattern 1A: zero-copy SOK
              rename_i r1A h1A
              cases hVal5
              obtain ⟨parentReg, hZc, hRestVal⟩ := except_bind_ok_dag h1A
              obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound ⟨hc0, hh0, hw0⟩ hSlicesM hPart hZc
              have hInvNext : LiveStateMatch out0 ((outId, ⟨outDims, fullOutT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: pruned) stConv := by
                refine ⟨hInvConv.1, fun v r d n hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hFullNorm⟩
                · have hmLoc := (List.mem_filter.mp hm').1
                  have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvConv.2 v r d n hmLoc
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLu; cases htvLu
                  exact ⟨hrv, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLu], hrm, hrn⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims fullOutT) hInvNext hRestVal
              refine ⟨vEnvF, stF, tsConv ++ tsAfter, remTasks, nextTaskIdF, locF,
                by rw [hTasksConv, hTasksAfter, List.append_assoc],
                by simp [hNextIdF, hAfterConvId]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans hInConv, fun hF => (hOutF hF).trans (hOutConv hF)⟩
              rw [runTasksFrom_append_dag, hRunConv]
              simp only [bind, Except.bind]
              rw [← hAfterConvId]
              exact hRunRest
            · -- Pattern 1B: materialized SOK (`sok_concat`)
              obtain ⟨⟨parentReg, afterJoinId, afterJoinTasks⟩, hMatSok, hRestVal⟩ := except_bind_ok_dag hVal5
              dsimp only at hRestVal
              obtain ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin,
                  hParentM, hInJoin, hOutJoin⟩ :=
                validateSokMatCopies_sound ⟨hc0, hh0, hw0⟩ hFullNorm hInvPruned hSlicesM hPart hMatSok
              have hInvNext : LiveStateMatch out0 ((outId, ⟨outDims, fullOutT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: pruned) stJoin := by
                refine ⟨hInvJoin.1, fun v r d n hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hFullNorm⟩
                · have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvJoin.2 v r d n hm'
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLu; cases htvLu
                  exact ⟨hrv, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLu], hrm, hrn⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims fullOutT) hInvNext hRestVal
              refine ⟨vEnvF, stF, tsConv ++ (tsJoin ++ tsAfter), remTasks, nextTaskIdF, locF,
                by rw [hTasksConv, hTasksJoin, hTasksAfter, List.append_assoc, List.append_assoc],
                by simp [hNextIdF, hAfterJoinId, hAfterConvId]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans (hInJoin.trans hInConv),
                fun hF => (hOutF hF).trans ((hOutJoin hF).trans (hOutConv hF))⟩
              rw [runTasksFrom_append_dag, hRunConv]
              simp only [bind, Except.bind]
              rw [← hAfterConvId, runTasksFrom_append_dag, hRunJoin]
              simp only [bind, Except.bind]
              rw [← hAfterJoinId]
              exact hRunRest
    | unary _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | binary _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | pePool _ _ _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | nePool _ _ _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | peReduce _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | neChannelReduce _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩

private theorem validateDagSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nodes : List DagAneNode} {tasks : List DecodedTask}
    {loc locFinal : LiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagSteps hwx info out0 totalTasks lastUse nodeIdx taskId nodes tasks loc = .ok locFinal) :
    ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
      Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
      LiveStateMatch out0 vEnvFinal locFinal stFinal := by
  unfold validateDagSteps at hVal
  obtain ⟨vEnvF, stF, tsConsumed, remTasks, _, locF, hTasks, _, hEv, hRun, hInvF, hFin, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV hDom hInv hVal
  cases remTasks with
  | nil =>
    cases hFin
    rw [List.append_nil] at hTasks
    subst hTasks
    exact ⟨vEnvF, stF, hEv, hRun, hInvF⟩
  | cons _ _ => cases hFin

-- ============================================================================
-- 4. Initial Input State, `validateDagHwx_sound`, and End-to-End `S_c2_dag`
-- ============================================================================

private theorem inputSurfRegion_stridesOk (s : ValidatedSurface) (d : TensorDims) :
    memPortStridesOk (inputSurfRegion s d).port d.c d.h d.w := by
  have hr : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr]; simp
  exact ⟨rfl, hr, hp, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hrow : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hr2 : surfRow d % 2 = 0 := by omega
  have hp2 : surfPlane d % 2 = 0 := by omega
  have hspEv : surfSpan d % 2 = 0 := by unfold surfSpan; rw [Nat.mul_mod, hp2]; simp
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := by
    have h1 : r.val * surfRow d + 2 * col.val < (r.val + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ r.isLt)
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := by
    unfold surfOffset surfSpan
    have h1 : ch.val * surfPlane d + r.val * surfRow d + 2 * col.val < (ch.val + 1) * surfPlane d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ ch.isLt)
  have hev : surfOffset d ch.val r.val col.val % 2 = 0 := by
    unfold surfOffset
    have h1 : (ch.val * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hp2]; simp
    have h2 : (r.val * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by simp [MemPort.offset, surfOffset]
  have ⟨hdP, hmP⟩ := div_mod_linear (a := ch.val) hrc
  have ⟨hdR, hmR⟩ := div_mod_linear (a := r.val) (show 2 * col.val < surfRow d by omega)
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) := by
    unfold surfOffset; omega
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := by rw [hAssoc]; exact hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := by
    rw [hAssoc]; exact hmP
  have hIdxLt : surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by omega
  have hMul : 2 * (surfOffset d ch.val r.val col.val / 2) = surfOffset d ch.val r.val col.val := by omega
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul,
    hdivP, hmodP, hdR, hmR, ch.isLt, r.isLt, show 2 * col.val / 2 = col.val by omega, col.isLt, and_self]

theorem find_zip_nodup {α β : Type} {f : α → UInt64} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (xs.map f).Nodup → (a, b) ∈ xs.zip ys →
      (xs.zip ys).find? (fun p => f p.1 == f a) = some (a, b)
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | x :: xs, y :: ys, a, b, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp
    · have hne : f x ≠ f a := fun hEq => hNotMem (List.mem_map.mpr ⟨a, (List.of_mem_zip hmRest).1, hEq.symm⟩)
      simp [beq_eq_false_iff_ne.mpr hne, find_zip_nodup hndRest hmRest]

private theorem initDagLoc_props :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {loc0 : LiveLocMap},
      initDagLoc ss inps = .ok loc0 →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ reg = inputSurfRegion s d ∧ normed = false)
  | [], [], _, h => by
    cases h
    exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initDagLoc at h
    obtain ⟨_, hSpan, h⟩ := except_bind_ok_dag h; have hSpan := beq_iff_eq.mp (guardOk_ok_dag hSpan)
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hLocRest⟩ := initDagLoc_props hRest
    refine ⟨fun s' inp' hm => ?_, fun v reg d normed hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨s, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨s', hm', hr', hn'⟩ := hLocRest v reg d normed hm'; exact ⟨s', List.mem_cons_of_mem _ hm', hr', hn'⟩

theorem mem_zip_ofFn_find {n : Nat} (ss : List ValidatedSurface)
    (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (hlen : ss.length = n) :
    ∀ {s : ValidatedSurface} {v : ValueId} {d : TensorDims},
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip (List.ofFn f) →
      ∃ (i : Fin n), (f i).dims = d ∧ (f i).id = v ∧
        (s, surfaceOf (f i).dims (g i)) ∈ ss.zip (List.ofFn fun j : Fin n => surfaceOf (f j).dims (g j)) ∧
        ((f i).id, (⟨(f i).dims, g i⟩ : DagVal)) ∈
          List.ofFn (fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) := by
  induction n generalizing ss with
  | zero => intro _ _ _ hm; simp [List.ofFn] at hm
  | succ k ih =>
    cases ss with
    | nil => simp at hlen
    | cons s0 srest =>
      intro s v d hm; rw [List.ofFn_succ] at hm
      rcases List.mem_cons.mp hm with heq | hmRest
      · obtain ⟨hs, hf⟩ := Prod.mk.inj heq; subst hs
        refine ⟨0, congrArg DagAneInput.dims hf.symm, congrArg DagAneInput.id hf.symm, ?_, ?_⟩
        · rw [List.ofFn_succ]; exact List.mem_cons_self ..
        · rw [List.ofFn_succ]; exact List.mem_cons_self ..
      · obtain ⟨i, hd, hid, hSurf, hEnv⟩ :=
          ih srest (fun j => f j.succ) (fun j => g j.succ) (by simpa using hlen) hmRest
        refine ⟨i.succ, hd, hid, ?_, ?_⟩
        · rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hSurf
        · rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hEnv

theorem lookupDagVal_of_mem_nodup :
    ∀ {env : DagEnv} {v : ValueId} {val : DagVal},
      (env.map Prod.fst).Nodup → (v, val) ∈ env → lookupDagVal env v = some val
  | [], _, _, _, hm => by cases hm
  | (k, _) :: rest, v, val, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp [lookupDagVal]
    · have hne : k ≠ v := fun hEq => by subst hEq; exact hNotMem (List.mem_map.mpr ⟨(k, val), hmRest, rfl⟩)
      unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hne, lookupDagVal_of_mem_nodup hndRest hmRest]

private theorem initDagEnv_dom (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

private theorem validateDagHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hTGe, hVal⟩ := except_bind_ok_dag hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ok_dag hTGe
  dsimp only at hVal
  have hAfterVar :
      (do
        let ins := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)
        let outs := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.output)
        guardOk (ins.size == desc.inputs.size)
          s!"DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
        guardOk (outs.size == 1)
          s!"DAG validator: expected 1 output surface, got {outs.size}"
        guardOk (decide (ins.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate input surface VM address"
        guardOk (decide (outs.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate output surface VM address"
        let out0 ← requireSome outs[0]? "DAG validator: missing output surface 0"
        let loc0 ← initDagLoc ins.toList desc.inputs.toList
        let lastUse := lastUseOf desc.nodes.toList desc.outId desc.nodes.size
        let locFinal ← validateDagSteps hwx info out0 tasks.size lastUse 0 0
          desc.nodes.toList tasks.toList loc0
        let (outReg, outDims, _) ← requireSome (lookupLoc locFinal desc.outId)
          s!"DAG validator: output value {desc.outId} missing from final live map"
        guardOk (decide (outDims = desc.outDims))
          s!"DAG validator: final output dims {repr outDims} != expected {repr desc.outDims}"
        guardOk (memRegionEquiv desc.outDims outReg (outputSurfRegion out0 desc.outDims))
          "DAG validator: final output region does not match output surface 0"
        guardOk (out0.span.toNat == surfSpan desc.outDims)
          s!"DAG validator: output surface span {out0.span.toNat} != expected {surfSpan desc.outDims}") = .ok () := by
    split at hVal
    · obtain ⟨_, _, hVal⟩ := except_bind_ok_dag hVal; exact hVal
    · exact hVal
  obtain ⟨_, hInSz, hVal⟩ := except_bind_ok_dag hAfterVar; have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSz)
  obtain ⟨_, hOutSz, hVal⟩ := except_bind_ok_dag hVal; have hOutSz := beq_iff_eq.mp (guardOk_ok_dag hOutSz)
  obtain ⟨_, hInNdB, hVal⟩ := except_bind_ok_dag hVal; have hInNdB := guardOk_ok_dag hInNdB
  obtain ⟨_, hOutNdB, hVal⟩ := except_bind_ok_dag hVal; have hOutNdB := guardOk_ok_dag hOutNdB
  obtain ⟨out0, hOut0, hVal⟩ := except_bind_ok_dag hVal; have hOut0 := requireSome_ok_dag hOut0
  obtain ⟨loc0, hLoc0, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨locFinal, hSteps, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨⟨outReg, outDims, outNorm⟩, hOutLoc, hVal1⟩ := except_bind_ok_dag hVal
  have hOutLoc := requireSome_ok_dag hOutLoc; dsimp only at hVal1
  obtain ⟨_, hOutDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hOutDimsEq : outDims = desc.outDims := of_decide_eq_true (guardOk_ok_dag hOutDimsEq)
  rcases hOutDimsEq with rfl
  obtain ⟨_, hOutRegEq, _⟩ := except_bind_ok_dag hVal2
  have hOutRegEq := guardOk_ok_dag hOutRegEq
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hLoc0Mem⟩ := initDagLoc_props hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [DagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [DagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  have hInv0 : LiveStateMatch out0 (initDagEnv desc xs) loc0 st0 := by
    refine ⟨⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq]⟩, ?_⟩
    intro v reg d normed hm
    obtain ⟨s, hsMem, rfl, rfl⟩ := hLoc0Mem v reg d normed hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    subst hd; subst hid
    have hEnvNd : ((initDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    exact ⟨⟨hPosI.1, hPosI.2.1, hPosI.2.2, inputSurfRegion_stridesOk s desc.inputs[i].dims⟩,
      xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem,
      ⟨surfaceOf desc.inputs[i].dims (xs i), hReadBuf,
        fun ch r col => surfaceOf_getD_inputPort desc.inputs[i].dims (xs i) ch r col⟩,
      fun hc => by cases hc⟩
  obtain ⟨vEnvFinal, stFinal, hEvNodes, hRunTasks, hInvFinal⟩ :=
    validateDagSteps_sound hNodesV (initDagEnv_dom desc xs) hInv0 hSteps
  rcases hInvFinal.1 with ⟨y, hyEq⟩
  have ⟨_, tOut, htOutLookup, hOutM0, _⟩ :=
    hInvFinal.2 desc.outId outReg desc.outDims outNorm (lookupLoc_mem hOutLoc)
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hOutRegEq) hOutM0 with ⟨bufOut, hReadOut, hElemOut⟩
  simp only [outputSurfRegion, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalEq : desc.evalTensor xs = some tOut := by simp [DagAneDesc.evalTensor, hEvNodes, htOutLookup]
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval; simp [hEvalEq]
  refine ⟨y, ?_, fun ch r col => ?_⟩
  · unfold Machine.runProgram
    have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [DagAneDesc.inputSurfaces, hInSz]
    simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
      hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
      fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
    rw [hRunTasks]; simp [hyEq, bind, Except.bind, pure, Except.pure]
  · rw [hEvalGet]
    have hOffEq : (outputSurfRegion out0 desc.outDims).port.offset ch.val r.val col.val =
        surfOffset desc.outDims ch.val r.val col.val := by simp [outputSurfRegion, MemPort.offset, surfOffset]
    unfold elem; rw [← hOffEq]; exact hElemOut ch r col

/-- Reusable Translation Validator soundness theorem for multi-task DAGs (any `strict : Bool`). -/
theorem validateDagHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateDagHwx_sound_desc aneIn hwx info strict (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

/-- When `validateDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a `DagAneProgram`. -/
theorem validateDagHwx_strict_extract
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateDagHwx aneIn hwx info true = .ok ()) :
    DagAneProgram aneIn := by
  unfold validateDagHwx at hVal
  cases hExt : extractDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [DagAneProgram, hExt]

-- ============================================================================
-- 4b. Multi-Output Packed Surface Soundness (`validatePackedOutputs_sound`, `validateMultiDagHwx_sound`)
-- ============================================================================

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 := by
  have hr : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr]; simp
  unfold surfSpan; rw [Nat.mul_mod, hp]; simp

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hacc
      unfold packedOutOffset.go
      have hNotLt : ¬ j < min oi outs.size := by omega
      simp only [hNotLt, ↓reduceDIte]
      exact hacc
    | succ r ih =>
      intro j acc hrem hacc
      unfold packedOutOffset.go
      have hLt : j < min oi outs.size := by omega
      simp only [hLt, ↓reduceDIte]
      have hSp : surfSpan outs[j].dims % 64 = 0 := surfSpan_dvd_64 _
      exact ih (j + 1) (acc + surfSpan outs[j].dims) (by omega) (by omega)
  exact hGo (min oi outs.size) 0 0 (by omega) rfl

theorem packedOutOffset_zero (outs : Array DagAneOutput) :
    packedOutOffset outs 0 = 0 := by
  unfold packedOutOffset packedOutOffset.go
  simp

theorem elemAt_zero_eq_elem (d : TensorDims) (y : Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elemAt d 0 y ch r col = elem d y ch r col := by
  unfold elemAt elem; simp

/-- Every already-packed logical output `j < oi` lives at `outputSurfRegionAt out0 d slotOff`
    in `st` and is recorded in `packedSlots`. -/
def PackedSlotsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnv : DagEnv) (st : ProgState) (oi : Nat)
    (packedSlots : List (MemRegion × TensorDims)) : Prop :=
  ∀ j (hj : j < oi) (hjSz : j < allOuts.size),
    let spec := allOuts[j]
    let expReg := outputSurfRegionAt out0 spec.dims (packedOutOffset allOuts j)
    (expReg, spec.dims) ∈ packedSlots ∧
    RegionValid expReg spec.dims ∧
    ∃ t : Tensor UInt16 spec.dims,
      lookupDagVal vEnv spec.id = some ⟨spec.dims, t⟩ ∧
      RegionMatches st expReg spec.dims t

/-- Soundness of trailing packed multi-output stores (`validatePackedOutputs`). -/
theorem validatePackedOutputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {allOuts : Array DagAneOutput} {vEnv : DagEnv} :
    ∀ {oi taskId : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnv loc st →
      PackedSlotsMatch out0 allOuts vEnv st oi packedSlots →
      validatePackedOutputs info out0 allOuts oi remOuts taskId tasks loc packedSlots = .ok () →
      ∃ stFinal y,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        stFinal.outputs = #[(out0, y)] ∧
        ∀ (idx : Fin allOuts.size),
          ∃ t : Tensor UInt16 allOuts[idx].dims,
            lookupDagVal vEnv allOuts[idx].id = some ⟨allOuts[idx].dims, t⟩ ∧
            RegionMatches stFinal
              (outputSurfRegionAt out0 allOuts[idx].dims (packedOutOffset allOuts idx.val))
              allOuts[idx].dims t
  | oi, taskId, [], tasks, loc, packedSlots, st, hLen, _, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    have hEmpty := guardOk_ok_dag hVal
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil =>
      rcases hInv.1 with ⟨y, hy⟩
      have hOiEq : oi = allOuts.size := by simp at hLen; exact hLen
      refine ⟨st, y, rfl, hy, fun idx => ?_⟩
      obtain ⟨_, _, t, hLu, hM⟩ := hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt
      exact ⟨t, hLu, hM⟩
  | oi, taskId, outSpec :: restOuts, tasks, loc, packedSlots, st, hLen, hIdxEq, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    obtain ⟨⟨curReg, curDims, curNorm⟩, hLocOut, hVal1⟩ := except_bind_ok_dag hVal
    have hLocOut := requireSome_ok_dag hLocOut; dsimp only at hVal1
    obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDimsEq : curDims = outSpec.dims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have hOiLt : oi < allOuts.size := by simp at hLen; omega
    have hSpecEq : outSpec = allOuts[oi] := by
      have h0 := hIdxEq 0 (by simp)
      simpa using h0
    have ⟨hCurV, tOut, htOutLu, hCurM, hCurN⟩ :=
      hInv.2 outSpec.id curReg outSpec.dims curNorm (lookupLoc_mem hLocOut)
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims := by
      have hr64 : surfRow outSpec.dims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outSpec.dims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      exact ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1,
        ⟨packedOutOffset_dvd_64 allOuts oi, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := by simp at hLen; omega
    have hIdxRest : ∀ k (hk : k < restOuts.length), restOuts[k] = allOuts[oi + 1 + k]'(by omega) := by
      intro k hk
      have hk1 := hIdxEq (k + 1) (by simp; omega)
      have hAdd : oi + (k + 1) = oi + 1 + k := by omega
      simpa [hAdd] using hk1
    let stillNeeded := restOuts.any (·.id == outSpec.id)
    let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := by
      intro e he
      dsimp only [loc'] at he
      split at he
      · exact he
      · exact (List.mem_filter.mp he).1
    by_cases hDirect : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, slotOff] at hDirect
      simp only [hDirect, ↓reduceIte] at hVal2
      obtain ⟨_, _, hRestVal⟩ := except_bind_ok_dag hVal2
      have hInv' : LiveStateMatch out0 vEnv loc' st :=
        ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (hLoc'Sub _ hm)⟩
      have hPacked' : PackedSlotsMatch out0 allOuts vEnv st (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
        intro j hj hjSz
        by_cases hjeq : j = oi
        · subst hjeq
          rw [← hSpecEq]
          exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
            memRegionEquiv_regionMatches (memRegionEquiv_symm hDirect) hCurM⟩
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact validatePackedOutputs_sound hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect
      simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hVal2
      obtain ⟨_, hNormOk, hVal3⟩ := except_bind_ok_dag hVal2; have hNormOk := guardOk_ok_dag hNormOk
      cases tasks with
      | nil => cases hVal3
      | cons task restTasks =>
        obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
        obtain ⟨_, hDstEq, hVal5⟩ := except_bind_ok_dag hVal4; have hDstEq := guardOk_ok_dag hDstEq
        obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
        obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
        obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
            ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
        let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
        have hInv1 : LiveStateMatch out0 vEnv loc' st1 := by
          refine ⟨hOuts1, fun v r d n hm => ?_⟩
          have hmLoc := hLoc'Sub _ hm
          have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hmLoc
          have hInAll : (v, r, d, n) ∈ packedLoc ++ loc := List.mem_append_right _ hmLoc
          exact ⟨hrv, tv, htvLu,
            hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hInAll)
              (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
        have hPacked1 : PackedSlotsMatch out0 allOuts vEnv st1 (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
          intro j hj hjSz
          by_cases hjeq : j = oi
          · subst hjeq
            rw [← hSpecEq]
            exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
              memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1⟩
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
            have hInPacked : (0, outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j),
                allOuts[j].dims, true) ∈ packedLoc :=
              List.mem_map.mpr ⟨_, hMem, rfl⟩
            have hInAll := List.mem_append_left loc hInPacked
            have hNotL2 : (outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j)).target ≠ .l2 := by
              simp [outputSurfRegionAt]
            exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu,
              hFrame1 _ _ tj hV hM (checkDisjointAll_elim hDisjAll _ _ _ _ hInAll)
                (fun hL2 => absurd hL2 hNotL2)⟩
        obtain ⟨stFinal, y, hRunRest, hyEq, hOutAll⟩ :=
          validatePackedOutputs_sound hLenRest hIdxRest hInv1 hPacked1 hRestVal
        exact ⟨stFinal, y,
          by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
          hyEq, hOutAll⟩

private theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

/-- Reusable Translation Validator soundness theorem for multi-output (`K ≥ 1`) unstripped DAGs
    (`validateMultiDagHwx`), supporting SOK channel-split dense convs, `cSlice`/`cConcat`, and
    ABI v3 packed multi-output surfaces. -/
theorem validateMultiDagHwx_sound
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  unfold validateMultiDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hTGe, hVal⟩ := except_bind_ok_dag hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ok_dag hTGe
  obtain ⟨_, hInSz, hVal⟩ := except_bind_ok_dag hVal; have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSz)
  obtain ⟨_, hOutSz, hVal⟩ := except_bind_ok_dag hVal; have hOutSz := beq_iff_eq.mp (guardOk_ok_dag hOutSz)
  obtain ⟨_, hInNdB, hVal⟩ := except_bind_ok_dag hVal; have hInNdB := guardOk_ok_dag hInNdB
  obtain ⟨_, hOutNdB, hVal⟩ := except_bind_ok_dag hVal; have hOutNdB := guardOk_ok_dag hOutNdB
  obtain ⟨out0, hOut0, hVal⟩ := except_bind_ok_dag hVal; have hOut0 := requireSome_ok_dag hOut0
  have hAfterSpan :
      (do
        let loc0 ← initDagLoc (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
        validateDagStepsWithCont hwx info out0 tasks.size lastUse
          (fun tid remTasks locF =>
            validatePackedOutputs info out0 desc.outputs 0 desc.outputs.toList tid remTasks locF [])
          0 0 desc.nodes.toList tasks.toList loc0) = .ok () := by
    dsimp only at hVal
    split at hVal
    · obtain ⟨_, _, hRest⟩ := except_bind_ok_dag hVal; exact hRest
    · obtain ⟨_, _, hRest⟩ := except_bind_ok_dag hVal; exact hRest
  obtain ⟨loc0, hLoc0, hSteps⟩ := except_bind_ok_dag hAfterSpan
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hLoc0Mem⟩ := initDagLoc_props hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [MultiDagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [MultiDagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hO1, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  have hInv0 : LiveStateMatch out0 (initMultiDagEnv desc xs) loc0 st0 := by
    refine ⟨⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq]⟩, ?_⟩
    intro v reg d normed hm
    obtain ⟨s, hsMem, rfl, rfl⟩ := hLoc0Mem v reg d normed hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    subst hd; subst hid
    have hEnvNd : ((initMultiDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initMultiDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initMultiDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    exact ⟨⟨hPosI.1, hPosI.2.1, hPosI.2.2, inputSurfRegion_stridesOk s desc.inputs[i].dims⟩,
      xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem,
      ⟨surfaceOf desc.inputs[i].dims (xs i), hReadBuf,
        fun ch r col => surfaceOf_getD_inputPort desc.inputs[i].dims (xs i) ch r col⟩,
      fun hc => by cases hc⟩
  obtain ⟨vEnvMid, stMid, tsCompute, remTasks, afterComputeId, locMid,
      hTasksSplit, hAfterComputeId, hEvNodes, hRunCompute, hInvMid, hPackVal, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV (initMultiDagEnv_dom desc xs) hInv0 hSteps
  obtain ⟨stFinal, y, hRunPack, hyEq, hOutAll⟩ :=
    validatePackedOutputs_sound
      (by simp) (fun k hk => by simp) hInvMid (fun _ hj _ => by omega) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 = .ok stFinal := by
    rw [hTasksSplit, runTasksFrom_append_dag, hRunCompute]
    simp only [bind, Except.bind]
    have hIdEq : 0 + tsCompute.length = afterComputeId := hAfterComputeId.symm
    rw [hIdEq]
    exact hRunPack
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · unfold Machine.runProgram
    have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [MultiDagAneDesc.inputSurfaces, hInSz]
    simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
      hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
      fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
    rw [hRunAll]; simp [hyEq, bind, Except.bind, pure, Except.pure]
  · obtain ⟨tOut, htOutLu, ⟨bufOut, hReadOut, hElemOut⟩⟩ := hOutAll oi
    simp only [outputSurfRegionAt, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
      ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
    have hEvalEq : desc.evalTensor xs oi = some tOut := by
      unfold MultiDagAneDesc.evalTensor
      rw [hEvNodes]
      dsimp only
      rw [htOutLu]
      simp
    have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
      unfold MultiDagAneDesc.eval; simp [hEvalEq]
    rw [hEvalGet]
    have hOffEq : (outputSurfRegionAt out0 desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val)).port.offset
        ch.val r.val col.val =
        packedOutOffset desc.outputs oi.val + surfOffset desc.outputs[oi].dims ch.val r.val col.val := by
      simp only [outputSurfRegionAt, MemPort.offset, surfOffset]; omega
    unfold elemAt; rw [← hOffEq]; exact hElemOut ch r col

/-- When `validateMultiDagHwx` succeeds with `strict = true`, `prog` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiDagHwx_strict_extract
    {prog : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiDagHwx prog hwx info true = .ok ()) :
    MultiDagAneProgram prog := by
  unfold validateMultiDagHwx at hVal
  cases hExt : extractMultiDagAne? prog with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

-- ============================================================================
-- 5. `compileAneProgram` Validation Gate & End-to-End `S_c2_dag`
-- ============================================================================

private theorem finalizeAneCompile_dag_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateDagHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            Vane.Backend.ValidateStripDag.validateStripDagHwx aneIn a c.hwx c.info false
          else
            Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter
    · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter
      · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hCond : (c.verifySummary.total == aneIn.graph.nodes.size) = true := by
    simp [htot]
  simp only [hCond, ↓reduceIte] at hAfter
  cases hDon : aneIn.donations.isEmpty with
  | true =>
    simp only [hDon, ↓reduceIte] at hAfter
    obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter
    cases hPure
    exact hVal
  | false =>
    unfold validateDagHwx extractDagAne?
    simp [hDon]

private theorem finalizeAneCompile_multi_dag_nonStrict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info false = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            Vane.Backend.ValidateStripDag.validateStripDagHwx aneIn a c.hwx c.info false
          else
            Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter
    · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter
      · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hCond : (c.verifySummary.total == aneIn.graph.nodes.size) = true := by
    simp [htot]
  simp only [hCond, hDon, Bool.false_eq_true, ↓reduceIte] at hAfter
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter
  cases hPure
  exact hVal

/-- Every unstripped `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`cm.verifySummary.total = aneIn.graph.nodes.size`) has passed `validateDagHwx`. -/
theorem compileAneProgram_dag_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateDagHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_dag h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_dag_sound h htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_dag_sound h htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_dag_sound h htot
        | (cases h; exact finalizeAneCompile_dag_sound ‹_› htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

/-- Every unstripped donated `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`aneIn.donations.isEmpty = false`, `cm.verifySummary.total = aneIn.graph.nodes.size`)
    has passed `validateMultiDagHwx`. -/
theorem compileAneProgram_multi_dag_nonStrict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info false = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_dag h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
        | (cases h; exact finalizeAneCompile_multi_dag_nonStrict_sound ‹_› hDon htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

/-- End-to-end soundness of C2's `compileAneProgram` for multi-task PE + NE Act DAGs. -/
theorem backend_dag_sound : Vane.Spec.S_c2_dag := by
  intro aneIn stripMode allowW aneOut cm hComp htot hDag xs
  exact validateDagHwx_sound aneIn cm.hwx cm.info false
    (compileAneProgram_dag_validated aneIn stripMode allowW aneOut cm hComp htot) hDag xs

/-- Unfolded form of `backend_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_dag_sound

end Vane.Proofs.V2