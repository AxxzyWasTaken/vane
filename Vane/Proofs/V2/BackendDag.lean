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
        · simp only [hSlotNe] at hOk
          obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
          obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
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

/-- Core multi-task translation-validation invariant. -/
def LiveStateMatch (out0 : ValidatedSurface) (vEnv : DagEnv) (loc : LiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  ∀ v reg d, (v, reg, d) ∈ loc →
    RegionValid reg d ∧
    ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ ∧ RegionMatches st reg d t

private theorem lookupLoc_mem {loc : LiveLocMap} {v : ValueId} {reg : MemRegion} {d : TensorDims}
    (h : lookupLoc loc v = some (reg, d)) : (v, reg, d) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat}
    {loc : LiveLocMap} (h : checkDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dl, (v, reg, dl) ∈ loc → regionDisjointFromWrite dst d reg dl = true := by
  induction loc with
  | nil => intro _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk⟩; unfold checkDisjointAll at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h
    intro v reg dl hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact guardOk_ok_dag h1
    · exact ih hrest v reg dl hm'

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
    ∀ v reg dl, (v, reg, dl) ∈ loc → reg.target = .l2 →
      ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dl.c dl.h dl.w } = true := by
  induction loc with
  | nil => intro _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk⟩; unfold checkStageDisjointAll at h
    intro v reg dl hm hL2
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      simp only [hL2] at h
      obtain ⟨_, h1, _⟩ := except_bind_ok_dag h
      exact checkStagesDisjointRange_elim h1
    · cases hrt : r.target <;> simp only [hrt] at h
      · exact ih h v reg dl hm' hL2
      · exact ih h v reg dl hm' hL2
      · obtain ⟨_, _, hrest⟩ := except_bind_ok_dag h; exact ih hrest v reg dl hm' hL2
      · exact ih h v reg dl hm' hL2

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
  have hSrcEq : src = srcReg := of_decide_eq_true (guardOk_ok_dag hSrcEq)
  rcases hSrcEq with rfl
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
  rcases hSrcM with ⟨srcBuf, hReadSrc, hSrcElem⟩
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
  have hEq1 : src1 = (if rev then zReg else xReg) := of_decide_eq_true (guardOk_ok_dag hEq1)
  rcases hEq1 with rfl
  obtain ⟨_, hEq2, hVal4⟩ := except_bind_ok_dag hVal3
  have hEq2 : src2 = (if rev then xReg else zReg) := of_decide_eq_true (guardOk_ok_dag hEq2)
  rcases hEq2 with rfl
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
  rcases hxM with ⟨bufX, hReadX, hElemX⟩
  rcases hzM with ⟨bufZ, hReadZ, hElemZ⟩
  let buf1 := if rev then bufZ else bufX
  let buf2 := if rev then bufX else bufZ
  have hRead1 : st.readBuf (if rev then zReg else xReg).target = .ok buf1 := by
    cases rev <;> simpa [buf1] using (by assumption)
  have hRead2 : st.readBuf (if rev then xReg else zReg).target = .ok buf2 := by
    cases rev <;> simpa [buf2] using (by assumption)
  have hR12 : ∀ (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w),
      buf1.getD ((if rev then zReg else xReg).port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch.val)
        (Machine.bcastIdx (if rev then dz else dx).h r.val)
        (Machine.bcastIdx (if rev then dz else dx).w col.val) / 2) none =
        some (if rev then tz.bget hbz ch r col else tx.bget hbx ch r col) ∧
      buf2.getD ((if rev then xReg else zReg).port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch.val)
        (Machine.bcastIdx (if rev then dx else dz).h r.val)
        (Machine.bcastIdx (if rev then dx else dz).w col.val) / 2) none =
        some (if rev then tx.bget hbx ch r col else tz.bget hbz ch r col) := by
    intro ch r col; cases rev
    · exact ⟨bcast_read_region hbx hElemX ch r col, bcast_read_region hbz hElemZ ch r col⟩
    · exact ⟨bcast_read_region hbz hElemZ ch r col, bcast_read_region hbx hElemX ch r col⟩
  have hAllRead : Machine.allCoords dout.c dout.h dout.w (fun ch y x =>
      (buf1.getD ((if rev then zReg else xReg).port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).isSome &&
      (buf2.getD ((if rev then xReg else zReg).port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      have ⟨hr1, hr2⟩ := hR12 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hr1, hr2]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch y x =>
      (buf1.getD ((if rev then zReg else xReg).port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).bind fun a =>
      (buf2.getD ((if rev then xReg else zReg).port.offset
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
    let pre := (l2AccessOfRegion (if rev then zReg else xReg) hw1.c hw1.h hw1.w false).toList ++
      (src1Stage?.map fun x => L2Access.mk x true).toList ++
      (l2AccessOfRegion (if rev then xReg else zReg) hw2.c hw2.h hw2.w false).toList ++
      (src2Stage?.map fun x => L2Access.mk x true).toList
    have hSplit : twoSrcL2Accesses (if rev then zReg else xReg) hw1.c hw1.h hw1.w
        (if rev then xReg else zReg) hw2.c hw2.h hw2.w dst dout.c dout.h dout.w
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
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2)
    (hDwC : isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1))
    (hActV : act.Valid)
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
      match (generalizing := false) bias? with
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
  obtain ⟨_, hBiasEq, hVal19⟩ := except_bind_ok_dag hVal18; have hBiasEq := beq_iff_eq.mp (guardOk_ok_dag hBiasEq)
  obtain ⟨_, hActOk, hVal20⟩ := except_bind_ok_dag hVal19
  have hPostEq : ∀ u : UInt16, neConvPostOp kern.relu kern.pwl? u = act.eval u := by
    intro u
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1, h.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1, h.2]
    | lut actOp =>
      obtain ⟨expPwl, hExpPwl, hPwlCheck⟩ := except_bind_ok_dag hActOk
      have hExpPwl := requireSome_ok_dag hExpPwl
      have h := guardOk_ok_dag hPwlCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.2]
      exact pwlLut_eval_eq_op hActV.1 hExpPwl u
  obtain ⟨src, hDecSrc, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hSrcEq, hVal22⟩ := except_bind_ok_dag hVal21
  have hSrcEq : src = srcReg := of_decide_eq_true (guardOk_ok_dag hSrcEq)
  rcases hSrcEq with rfl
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
  rcases hSrcM with ⟨srcBuf, hReadSrc, hSrcElem⟩
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ convHinReg_le inDims.h kh sy pt outDims.h
  have hWinLe : win ≤ inDims.w := hWinEq ▸ convWinReg_le inDims.w kw sx pl outDims.w
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩]; rfl
  have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (neConvPostOp kern.relu kern.pwl?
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
      cases hbi : bias? with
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
      rw [hSrcElem ⟨_, hChLt⟩ ⟨y, hyFull⟩ ⟨x, hxFull⟩]
      simp [readIn, hChLt, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun oc oy ox =>
      some (neConvPostOp kern.relu kern.pwl?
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

private theorem liveStateMatch_after_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {taskId : Nat}
    {outId : ValueId} {outDims : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 outDims}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims) :: (loc.filter fun e => lastUse e.1 > taskId)) st' := by
  refine ⟨hOuts', ?_⟩
  intro v reg d hm
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hDstV, outT, by simp [lookupDagVal], hDstM⟩
  · have hmLoc := (List.mem_filter.mp hm').1
    have ⟨hRegV, t, htLookup, hRegM⟩ := hInv.2 v reg d hmLoc
    have hDisj := checkDisjointAll_elim hDisjAll v reg d hmLoc
    have hStDisj := checkStageDisjointAll_elim hStageAll v reg d hmLoc
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hRegV, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup],
      hFrame reg d t hRegV hRegM hDisj hStDisj⟩

private theorem lookupDagVal_none_of_shape_none {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with | none => rfl | some _ => simp [hl] at h

private theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse taskId nd task loc = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' := by
  unfold validateDagStep at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
  obtain ⟨⟨dst, stages⟩, hBody, hTail⟩ := except_bind_ok_dag hVal; dsimp only at hTail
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
    obtain ⟨⟨srcReg, srcDims⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcDims = dims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have ⟨_, t, htLookup, hSrcM⟩ := hInv.2 inId srcReg dims (lookupLoc_mem hLocIn)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv) := by
      simp [evalDagNode, htLookup]
    cases op with
    | peAbs =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := except_bind_ok_dag hBody; have hOpFind := requireSome_ok_dag hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := except_bind_ok_dag hBody; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .abs)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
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
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .square)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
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
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne
          (peF16Chain
            (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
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
      obtain ⟨_, hNoSh, hBody⟩ := except_bind_ok_dag hBody; have hNoSh := beq_iff_eq.mp (guardOk_ok_dag hNoSh)
      obtain ⟨_, hScReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hSc, hBody⟩ := except_bind_ok_dag hBody; have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
      have hClsNeOrView : classifyTask task = .neAct ∨ classifyTask task = .neView := by
        cases actOp <;> simp only [Bool.or_eq_true] at hClsRaw
        · rcases hClsRaw with h1 | h2
          · exact Or.inl (taskKind_eq_of_beq h1)
          · exact Or.inr (taskKind_eq_of_beq h2)
        all_goals exact Or.inl (taskKind_eq_of_beq hClsRaw)
      cases hExp : expectedPwlLut? actOp with
      | none =>
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hOne⟩ := except_bind_ok_dag hBody
        have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨hLut0, hReluEq⟩
        cases hop : actOp with
        | copy =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neNorm
          refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
            validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neRelu
          refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
            liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
          simp [hop, expectedPwlLut?] at hExp
      | some expPwl =>
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hBody⟩ := except_bind_ok_dag hBody
        have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨hLut1, hRelu0⟩
        obtain ⟨pwl, hLutTbl, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hPwlEq, hOne⟩ := except_bind_ok_dag hBody
        have hPwlEq := beq_iff_eq.mp (guardOk_ok_dag hPwlEq); subst hPwlEq
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
          validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne pwl.eval
        have hFunEq : (fun ch r col => pwl.eval (t ch r col)) =
            (fun ch r col => evalDagUnaryOp (.neAct actOp) (t ch r col)) :=
          funext fun ch => funext fun r => funext fun col => pwlLut_eval_eq_op hOpV hExp (t ch r col)
        rw [hFunEq] at hDstM
        refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
          liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
        unfold Machine.stepTask
        rcases hClsNeOrView with hCls | hCls <;>
        · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
            hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
            hLutDec, hLut1, hRelu0, hScReg, hScDec, hSc, hLutTbl, bne_self_eq_false, beq_self_eq_true,
            Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
            show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
            Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨xReg, xD⟩, hLocX, hBody1⟩ := except_bind_ok_dag hBody
    have hLocX := requireSome_ok_dag hLocX; dsimp only at hBody1
    obtain ⟨⟨zReg, zD⟩, hLocZ, hBody2⟩ := except_bind_ok_dag hBody1
    have hLocZ := requireSome_ok_dag hLocZ; dsimp only at hBody2
    obtain ⟨_, hDms, hBody3⟩ := except_bind_ok_dag hBody2
    have ⟨hxEq, hzEq⟩ : xD = xDims ∧ zD = zDims := of_decide_eq_true (guardOk_ok_dag hDms)
    rcases hxEq.symm with rfl; rcases hzEq.symm with rfl
    obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody3; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeEq, hTwo⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
    have ⟨_, tx, htxLookup, hxM⟩ := hInv.2 xId xReg xDims (lookupLoc_mem hLocX)
    have ⟨_, tz, htzLookup, hzM⟩ := hInv.2 zId zReg zDims (lookupLoc_mem hLocZ)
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
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
      validateDagTwoSrc_sound ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hTwo
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims outT,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, hDwC, _, _, _, _, hActV⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hConv⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM⟩ := hInv.2 inId srcReg inDims (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, _, hFrame⟩ :=
      validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hInv.1 hSrcM hConv
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act) =
        some ((outId, ⟨outDims, fun ch r col =>
          act.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sy sx pt pl isDw
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            (fun oc ci tp => weights.getD ((oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
            (fun oc => match (generalizing := false) bias? with | none => 0x0000 | some b => b.getD oc 0x0000)
            ch.val r.val col.val)⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM hFrame hDisjAll hStageAll⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep

private theorem validateDagSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} :
    ∀ {taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc locFinal : LiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagSteps hwx info out0 totalTasks lastUse taskId nodes tasks loc = .ok locFinal →
      ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal
  | _, _, _, vEnv, [], [], _, _, st, _, _, hInv, hVal => by cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv⟩
  | _, _, _, _, [], _ :: _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _ :: _, [], _, _, _, _, _, _, hVal => by cases hVal
  | taskId, _, _, _, nd :: nds, task :: tasks, _, _, _, ⟨hndV, hrestV⟩, hDom, hInv, hVal => by
    unfold validateDagSteps at hVal
    obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv'⟩ := validateDagStep_sound hndV hDom hInv hStepVal
    obtain ⟨vEnvF, stF, hEvRest, hRunRest, hInvF⟩ := validateDagSteps_sound hrestV hDom' hInv' hRestVal
    exact ⟨vEnvF, stF, by simp [evalDagNodes, hEv1, hEvRest],
      by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF⟩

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
      (∀ v reg d, (v, reg, d) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ reg = inputSurfRegion s d)
  | [], [], _, h => by
    cases h
    exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initDagLoc at h
    obtain ⟨_, hSpan, h⟩ := except_bind_ok_dag h; have hSpan := beq_iff_eq.mp (guardOk_ok_dag hSpan)
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hLocRest⟩ := initDagLoc_props hRest
    refine ⟨fun s' inp' hm => ?_, fun v reg d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨s, List.mem_cons_self .., rfl⟩
      · obtain ⟨s', hm', hr'⟩ := hLocRest v reg d hm'; exact ⟨s', List.mem_cons_of_mem _ hm', hr'⟩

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
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    (hVal : validateDagHwx aneIn hwx info = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hTGe, hVal⟩ := except_bind_ok_dag hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ok_dag hTGe
  obtain ⟨_, _, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hInSz, hVal⟩ := except_bind_ok_dag hVal; have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSz)
  obtain ⟨_, hOutSz, hVal⟩ := except_bind_ok_dag hVal; have hOutSz := beq_iff_eq.mp (guardOk_ok_dag hOutSz)
  obtain ⟨_, hInNdB, hVal⟩ := except_bind_ok_dag hVal; have hInNdB := guardOk_ok_dag hInNdB
  obtain ⟨_, hOutNdB, hVal⟩ := except_bind_ok_dag hVal; have hOutNdB := guardOk_ok_dag hOutNdB
  obtain ⟨out0, hOut0, hVal⟩ := except_bind_ok_dag hVal; have hOut0 := requireSome_ok_dag hOut0
  obtain ⟨loc0, hLoc0, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨locFinal, hSteps, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨⟨outReg, outDims⟩, hOutLoc, hVal1⟩ := except_bind_ok_dag hVal
  have hOutLoc := requireSome_ok_dag hOutLoc; dsimp only at hVal1
  obtain ⟨_, hOutDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hOutDimsEq : outDims = desc.outDims := of_decide_eq_true (guardOk_ok_dag hOutDimsEq)
  rcases hOutDimsEq with rfl
  obtain ⟨_, hOutRegEq, _⟩ := except_bind_ok_dag hVal2
  have hOutRegEq : outReg = outputSurfRegion out0 desc.outDims := of_decide_eq_true (guardOk_ok_dag hOutRegEq)
  rcases hOutRegEq with rfl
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
    intro v reg d hm
    obtain ⟨s, hsMem, rfl⟩ := hLoc0Mem v reg d hm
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
        fun ch r col => surfaceOf_getD_inputPort desc.inputs[i].dims (xs i) ch r col⟩⟩
  obtain ⟨vEnvFinal, stFinal, hEvNodes, hRunTasks, hInvFinal⟩ :=
    validateDagSteps_sound hNodesV (initDagEnv_dom desc xs) hInv0 hSteps
  rcases hInvFinal.1 with ⟨y, hyEq⟩
  have ⟨_, tOut, htOutLookup, ⟨bufOut, hReadOut, hElemOut⟩⟩ :=
    hInvFinal.2 desc.outId (outputSurfRegion out0 desc.outDims) desc.outDims (lookupLoc_mem hOutLoc)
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

/-- Reusable Translation Validator soundness theorem for multi-task PE + NE Act DAGs. -/
theorem validateDagHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (hVal : validateDagHwx aneIn hwx info = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateDagHwx_sound_desc aneIn hwx info (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

-- ============================================================================
-- 5. `compileAneProgram` Validation Gate & End-to-End `S_c2_dag`
-- ============================================================================

private theorem finalizeAneCompile_dag_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateDagHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    by_cases h2 : (c.verifySummary.total == aneIn.graph.nodes.size) = true
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h
      cases hPure; exact hVal
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨_, _, hPure⟩ := except_bind_ok_dag h; cases hPure; simp [htot] at h2
      · cases h; simp [htot] at h2
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (c.verifySummary.total == aneIn.graph.nodes.size) = true
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h
      cases hPure; exact hVal
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨_, _, hPure⟩ := except_bind_ok_dag h; cases hPure; simp [htot] at h2
      · cases h; simp [htot] at h2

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
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

/-- End-to-end soundness of C2's `compileAneProgram` for multi-task PE + NE Act DAGs. -/
theorem backend_dag_sound : Vane.Spec.S_c2_dag := by
  intro aneIn stripMode allowW aneOut cm hComp htot hDag xs
  exact validateDagHwx_sound aneIn cm.hwx cm.info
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