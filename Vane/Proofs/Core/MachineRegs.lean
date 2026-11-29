import Vane.Proofs.Core.PeEmit
import Vane.Spec.Machine

/-!
# Register lookups of the machine model

`Vane.Spec.Machine.run` reads a task through `Array.find?` on its decoded writes. `Writes`
names the one fact every such read needs ("the lookup of this address finds this value and
BAR slot"), and the lemmas here turn it into the results of the model's readers: `reg`,
`decodeFieldChecked` on the words a one-source PE task carries, and `classifyTask`.

`UnaryTask` collects the lookups `run` performs before it touches a port. It is stated about an
arbitrary array of writes, so the run theorem in `MachineRun` does not know where the task
came from.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Verify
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

theorem decodeFieldChecked_peCommon_oneSrc :
    decodeFieldChecked peCommonLayout peCommonOneSrcValue "mode" = .ok peCommonOneSrcValue := by
  decode_field peCommonLayout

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

/-! ## The op word -/

/-- The `peOp` word of a modelled unary op. -/
def unaryOpWord : UnaryOp → UInt32
  | .abs => peOpAbsValue
  | .square => peOpSquareValue

/-! ## Classification -/

open Lean in
/-- `verifyPriv(c)` is the private constant `c` of `Vane.Verify`. -/
macro "verifyPriv(" x:ident ")" : term =>
  pure (mkIdent ((Name.num `_private.Vane.Verify 0) ++ x.getId))

theorem findDecodedWrite_eq (ws : Array DecodedWrite) (a : Nat) :
    verifyPriv(Vane.Verify.findDecodedWrite) ws a = ws.find? (fun w => w.byteAddr == a) := rfl

/-- A task that writes `peTile` and whose `peCommon` is the one-source value is a PE
    elementwise task. -/
theorem classifyTask_peOp (task : DecodedTask) {vT : UInt32} {sT sC : Option UInt8}
    (hT : Writes task.writes regPeTile vT sT)
    (hC : Writes task.writes regPeCommon peCommonOneSrcValue sC) : classifyTask task = .peOp := by
  obtain ⟨wT, hTf, -, -⟩ := hT
  obtain ⟨wC, hCf, hCv, -⟩ := hC
  unfold classifyTask
  simp (decide := true) only [findDecodedWrite_eq, hTf, hCf, hCv, Option.isSome_some, Bool.true_or,
    ↓reduceIte]

/-! ## The registers of a one-source unary task -/

/-- What `Machine.run` reads from the writes `ws` of a one-source unary PE task of shape
    `c × h × w` with op `uop`, before it looks at the ports. `direct` is the result port's
    direct flag, which the model ignores. -/
structure UnaryTask (ws : Array DecodedWrite) (c h w : Nat) (uop : UnaryOp) (direct : Bool) : Prop where
  nodup : (ws.map (·.byteAddr)).toList.Nodup
  /-- Every register written is in the model's register set. -/
  known : ws.find? (fun w => !knownRegs.contains w.byteAddr) = none
  c_pos : 1 ≤ c
  c_le : c ≤ maxU32Nat
  h_pos : 1 ≤ h
  h_le : h ≤ 65535
  w_pos : 1 ≤ w
  w_le : w ≤ 65535
  peCommon : Writes ws regPeCommon peCommonOneSrcValue none
  peOp : Writes ws regPeOp (unaryOpWord uop) none
  win : Writes ws regWin w.toUInt32 none
  hin : Writes ws regHin h.toUInt32 none
  cin : Writes ws regCin c.toUInt32 none
  wout : Writes ws regWout w.toUInt32 none
  hout : Writes ws regHout h.toUInt32 none
  cout : Writes ws regCout c.toUInt32 none
  batch : Writes ws regBatchN 1 none
  src1Cfg : Writes ws regSrc1Cfg peSrc1CfgWord none
  src2Cfg : Writes ws regSrc2Cfg src2CfgValue none
  resCfg : Writes ws regResCfg (peResCfgWord direct) none
  src1Fmt : Writes ws regSrc1Fmt srcFmtWordP1 none
  resFmt : Writes ws regResFmt resFmtWordP1 none

/-- A 16-bit dimension register of a `UnaryTask` decodes to the dimension. -/
theorem decodeFieldChecked_dim (name : String) (n : Nat) (h : n ≤ 65535) :
    decodeFieldChecked (dim16Layout name) n.toUInt32 "val" = .ok n.toUInt32 :=
  decodeFieldChecked_dim16 name _ (by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega)

end Vane.Proofs.Core
