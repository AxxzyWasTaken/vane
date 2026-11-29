import Vane.Proofs.Core.PeEmit
import Vane.Spec.Machine

/-!
# Register lookups of the machine model

`Vane.Spec.Machine.run` reads a task through `Array.find?` on its decoded writes. `Writes`
names the one fact every such read needs ("the lookup of this address finds this value and
BAR slot"), and the lemmas here turn it into the results of the model's readers: `reg`,
`decodeFieldChecked` on the words a PE task carries, `classifyTask`, `chainConst` and `srcDims`.

`PeTaskRegs` collects the lookups every modelled task shares: the dimension block
(`decodeDims`) and the port configuration (`checkIo`). It is stated about an arbitrary array of
writes, with the source count and the result port's direct flag as parameters, so the run
theorems in `MachineRun` do not know where the task came from.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.HwxRoundTrip

/-! ## Lookups -/

/-- Looking up register `a` in `ws` finds a write of `v` with BAR slot `s`. -/
def Writes (ws : Array DecodedWrite) (a : Nat) (v : UInt32) (s : Option UInt8) : Prop :=
  ∃ w, ws.find? (fun w => w.byteAddr == a) = some w ∧ w.value = v ∧ w.barSlot = s

theorem Writes.reg {ws : Array DecodedWrite} {a : Nat} {v : UInt32} {s : Option UInt8}
    (h : Writes ws a v s) (name : String) : reg ws a name = .ok v := by
  obtain ⟨w, hf, rfl, -⟩ := h
  unfold Vane.Spec.Machine.reg
  rw [hf]

/-- In a list of keys with distinct addresses, the lookup of a member's address finds it. -/
theorem find?_addr_of_mem {l : List WriteKey} (hN : (l.map (·.1)).Nodup) {k : WriteKey} (hk : k ∈ l) :
    l.find? (fun x => x.1 == k.1) = some k := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hN
    rcases List.mem_cons.mp hk with rfl | hk'
    · simp
    · have hne : (x.1 == k.1) = false := by
        rw [beq_eq_false_iff_ne]
        rintro heq
        exact hN.1 (heq ▸ List.mem_map_of_mem hk')
      rw [List.find?_cons, hne]
      exact ih hN.2 hk'

/-! ## Words -/

theorem u32_and_mask16 (v : UInt32) (h : v.toNat < 65536) : v &&& 0xffff = v := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) h

theorem u32_and_not_mask16 (v : UInt32) (h : v.toNat < 65536) : v &&& ~~~0xffff = 0 := by
  rw [← u32_and_mask16 v h, UInt32.and_assoc]
  simp

/-- Evaluates `decodeFieldChecked` on a concrete layout. -/
macro "decode_field" lay:ident : tactic =>
  `(tactic| (
    simp (decide := true) [decodeFieldChecked, validateWordBits, validateWordLayout, $lay:ident,
      validateWordLayoutFields, BitField.mask, BitField.maskNat, findBitField?, decodeField, bind,
      Except.bind]))

/-- A 16-bit dimension register holding a value below `2^16` decodes to that value. -/
theorem decodeFieldChecked_dim16 (name : String) (v : UInt32) (h : v.toNat < 65536) :
    decodeFieldChecked (dim16Layout name) v "val" = .ok v := by
  decode_field dim16Layout
  simp only [u32_and_not_mask16 v h, u32_and_mask16 v h, ↓reduceIte]

theorem decodeFieldChecked_peCommon (twoSrc : Bool) :
    decodeFieldChecked peCommonLayout (peCommonWord twoSrc) "mode" = .ok (peCommonWord twoSrc) := by
  cases twoSrc <;> decode_field peCommonLayout

theorem decodeFieldChecked_src1Cfg_mode (name : String) :
    decodeFieldChecked (portCfgMultiLayout name) peSrc1CfgWord "mode" = .ok portModeDma := by
  decode_field portCfgMultiLayout

theorem decodeFieldChecked_src1Cfg_P (name : String) :
    decodeFieldChecked (portCfgMultiLayout name) peSrc1CfgWord "P" = .ok 1 := by
  decode_field portCfgMultiLayout

/-- Direct and staged result ports differ in bit 3 only: both are DMA ports. -/
theorem decodeFieldChecked_resCfg_mode (direct : Bool) :
    decodeFieldChecked resCfgMultiLayout (peResCfgWord direct) "mode" = .ok portModeDma := by
  cases direct <;> decode_field resCfgMultiLayout

theorem decodeFieldChecked_resCfg_P (direct : Bool) :
    decodeFieldChecked resCfgMultiLayout (peResCfgWord direct) "P" = .ok 1 := by
  cases direct <;> decode_field resCfgMultiLayout

/-- A 16-bit dimension register holding a dimension decodes to it. -/
theorem decodeFieldChecked_dim (name : String) (n : Nat) (h : n ≤ 65535) :
    decodeFieldChecked (dim16Layout name) n.toUInt32 "val" = .ok n.toUInt32 :=
  decodeFieldChecked_dim16 name _ (by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega)

/-! ## The op words -/

/-- The `peOp` word of a modelled unary op. -/
def unaryOpWord : UnaryOp → UInt32
  | .abs => peOpAbsValue
  | .square => peOpSquareValue

/-- The `peOp` word of a modelled two-source op. -/
def binaryOpWord : BinaryOp → UInt32
  | .add => peOpAddValue
  | .sub => peOpSubValue
  | .mul => peOpMulValue
  | .max => peOpMaxValue
  | .min => peOpMinValue

theorem binaryOp_ofWord (bop : BinaryOp) : BinaryOp.ofWord? (binaryOpWord bop) = some bop := by
  cases bop <;> decide

/-! ## Chain constants -/

/-- `chainConst` on a constant register that is absent, or holds a widened fp16 word. -/
theorem chainConst_ok {α : Type} [PeScalar α] (ws : Array DecodedWrite) (a : Nat) (name : String)
    (v? : Option UInt32)
    (h : match v? with
      | some v => (∃ s, Writes ws a v s) ∧ isWidenedF16 v = true
      | none => ws.find? (fun w => w.byteAddr == a) = none) :
    chainConst (α := α) ws a name = .ok (v?.map PeScalar.const) := by
  unfold chainConst
  rcases v? with _ | v
  · rw [h]; rfl
  · obtain ⟨⟨s, w, hf, rfl, -⟩, hW⟩ := h
    rw [hf]
    simp [hW, pure, Except.pure]

/-! ## Broadcast flags -/

/-- A source shape fits the output shape: on every axis it has the output size or size 1. -/
def BcastInto (s o : TensorDims) : Prop :=
  (s.c = o.c ∨ s.c = 1) ∧ (s.h = o.h ∨ s.h = 1) ∧ (s.w = o.w ∨ s.w = 1)

/-- Non-empty broadcast-compatible sources each fit their broadcast shape. -/
theorem bcastInto_of_compat {s1 s2 : TensorDims} (h1 : DimsInRange s1) (h2 : DimsInRange s2)
    (h : BcastCompat s1 s2) : BcastInto s1 (bcastDims s1 s2) ∧ BcastInto s2 (bcastDims s1 s2) := by
  obtain ⟨hc, hh, hw⟩ := h
  unfold DimsInRange at h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only [bcastDims, Nat.max_def] <;> split <;> omega

/-- A source that fits a non-empty output shape is no taller and no wider than it. -/
theorem BcastInto.le {s o : TensorDims} (h : BcastInto s o) (ho : DimsInRange o) : s.h ≤ o.h ∧ s.w ≤ o.w := by
  obtain ⟨-, h2, h3⟩ := h
  unfold DimsInRange at ho
  omega

/-- The size the model reads off a broadcast flag is the source size. -/
theorem bcastAxis {s o : Nat} (h : s = o ∨ s = 1) : (if peBcastFlag s o == 1 then 1 else o) = s := by
  unfold peBcastFlag
  by_cases hso : s = o
  · subst hso; simp
  · have h1 : s = 1 := by omega
    simp [h1, show ¬ (1 = o) from fun h => hso (h1.trans h)]

/-- `srcDims` on the `peBcast` word of a task returns the shapes of its two hardware sources. -/
theorem srcDims_peBcastWord (o s1 s2 : TensorDims) (h1 : BcastInto s1 o) (h2 : BcastInto s2 o) :
    srcDims (peBcastWord o s1 s2) "src1" o.c o.h o.w = .ok (s1.c, s1.h, s1.w) ∧
    srcDims (peBcastWord o s1 s2) "src2" o.c o.h o.w = .ok (s2.c, s2.h, s2.w) := by
  have hEnc := (encodeWord_peBcast _ _ _ _ _ _ (peBcastWord o s1 s2)).mpr
    ⟨peBcastFlag_lt s1.w o.w, peBcastFlag_lt s1.h o.h, peBcastFlag_lt s1.c o.c, peBcastFlag_lt s2.w o.w,
      peBcastFlag_lt s2.h o.h, peBcastFlag_lt s2.c o.c, rfl⟩
  have hF := fun fname val hfind =>
    Vane.Proofs.encodeWord_decodeFieldChecked peBcastLayout _ _ fname val hEnc hfind
  simp only [srcDims, String.reduceAppend, hF "src1C" _ rfl, hF "src1H" _ rfl, hF "src1W" _ rfl,
    hF "src2C" _ rfl, hF "src2H" _ rfl, hF "src2W" _ rfl, bind, Except.bind, pure, Except.pure,
    bcastAxis h1.1, bcastAxis h1.2.1, bcastAxis h1.2.2, bcastAxis h2.1, bcastAxis h2.2.1, bcastAxis h2.2.2,
    and_self]

/-! ## Classification -/

open Lean in
/-- `verifyPriv(c)` is the private constant `c` of `Vane.Verify`. -/
macro "verifyPriv(" x:ident ")" : term =>
  pure (mkIdent ((Name.num `_private.Vane.Verify 0) ++ x.getId))

theorem findDecodedWrite_eq (ws : Array DecodedWrite) (a : Nat) :
    verifyPriv(Vane.Verify.findDecodedWrite) ws a = ws.find? (fun w => w.byteAddr == a) := rfl

/-- A task that writes `peTile` and whose `peCommon` is the one-source or the two-source value
    is a PE elementwise task. -/
theorem classifyTask_peOp (task : DecodedTask) {vT : UInt32} {sT sC : Option UInt8} (twoSrc : Bool)
    (hT : Writes task.writes regPeTile vT sT)
    (hC : Writes task.writes regPeCommon (peCommonWord twoSrc) sC) : classifyTask task = .peOp := by
  obtain ⟨wT, hTf, -, -⟩ := hT
  obtain ⟨wC, hCf, hCv, -⟩ := hC
  unfold classifyTask
  cases twoSrc <;>
    simp (decide := true) only [findDecodedWrite_eq, hTf, hCf, hCv, peCommonWord_false, peCommonWord_true,
      Option.isSome_some, Bool.true_or, ↓reduceIte]

/-! ## The registers every modelled task shares -/

/-- What the model reads from the writes `ws` of a PE task with output shape `c × h × w` in its
    dimension block and port configuration. `twoSrc` selects the PE mode and the second source
    port's configuration; `direct` is the result port's direct flag, which the model ignores. -/
structure PeTaskRegs (ws : Array DecodedWrite) (c h w : Nat) (twoSrc direct : Bool) : Prop where
  nodup : (ws.map (·.byteAddr)).toList.Nodup
  c_pos : 1 ≤ c
  c_le : c ≤ maxU32Nat
  h_pos : 1 ≤ h
  h_le : h ≤ 65535
  w_pos : 1 ≤ w
  w_le : w ≤ 65535
  peCommon : Writes ws regPeCommon (peCommonWord twoSrc) none
  win : Writes ws regWin w.toUInt32 none
  hin : Writes ws regHin h.toUInt32 none
  cin : Writes ws regCin c.toUInt32 none
  wout : Writes ws regWout w.toUInt32 none
  hout : Writes ws regHout h.toUInt32 none
  cout : Writes ws regCout c.toUInt32 none
  batch : Writes ws regBatchN 1 none
  src1Cfg : Writes ws regSrc1Cfg peSrc1CfgWord none
  src2Cfg : Writes ws regSrc2Cfg (peSrc2CfgWord twoSrc) none
  resCfg : Writes ws regResCfg (peResCfgWord direct) none
  src1Fmt : Writes ws regSrc1Fmt srcFmtWordP1 none
  resFmt : Writes ws regResFmt resFmtWordP1 none

namespace PeTaskRegs

variable {ws : Array DecodedWrite} {c h w : Nat} {twoSrc direct : Bool}

/-- The dimension block decodes to the output shape. -/
theorem decodeDims (hT : PeTaskRegs ws c h w twoSrc direct) : decodeDims ws = .ok (c, h, w) := by
  obtain ⟨wB, hBF, hBV, -⟩ := hT.batch
  have hw := u32_toNat_of_le w (by have := hT.w_le; unfold maxU32Nat; omega)
  have hh := u32_toNat_of_le h (by have := hT.h_le; unfold maxU32Nat; omega)
  have hc := u32_toNat_of_le c hT.c_le
  have hw0 : w ≠ 0 := by have := hT.w_pos; omega
  have hh0 : h ≠ 0 := by have := hT.h_pos; omega
  have hc0 : c ≠ 0 := by have := hT.c_pos; omega
  simp [Vane.Spec.Machine.decodeDims, hT.win.reg, hT.hin.reg, hT.cin.reg, hT.wout.reg, hT.hout.reg, hT.cout.reg,
    decodeFieldChecked_dim _ _ hT.w_le, decodeFieldChecked_dim _ _ hT.h_le, hw, hh, hc, hw0, hh0, hc0, hBF, hBV,
    bind, Except.bind, pure, Except.pure]

/-- Source 1 and the result are DMA ports at `P = 1` in the fp16 formats. -/
theorem checkIo (hT : PeTaskRegs ws c h w twoSrc direct) : checkIo ws = .ok () := by
  simp [Vane.Spec.Machine.checkIo, hT.src1Cfg.reg, decodeFieldChecked_src1Cfg_mode, decodeFieldChecked_src1Cfg_P,
    hT.resCfg.reg, decodeFieldChecked_resCfg_mode, decodeFieldChecked_resCfg_P, hT.src1Fmt.reg, hT.resFmt.reg,
    bind, Except.bind, pure, Except.pure]

end PeTaskRegs

end Vane.Proofs.Core
