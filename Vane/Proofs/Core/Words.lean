import Vane.Proofs.Core.PeAttr
import Vane.Proofs.Core.Records

/-!
# Checked conversions and register words in closed form

`encodeWord` validates its layout and range-checks every field before OR-ing the fields
together. For the layouts and field values the single-task PE path uses, the lemmas here give
the range conditions and the resulting word explicitly, so later proofs never unfold
`encodeWord`. Words whose fields are all constants are given as equations; words with a
variable field as an `iff` with the field's range.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-! ## `Except` helpers -/

theorem except_if_throw_ok_iff {α : Type} {c : Prop} [Decidable c] {msg : String}
    {e : Except String α} {b : α} :
    ((if c then (throw msg >>= fun (_ : PUnit) => e) else e) = .ok b) ↔ ¬ c ∧ e = .ok b := by
  by_cases hc : c <;> simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem except_bind_unit_ok_iff {β : Type} {m : Except String Unit} {k : Unit → Except String β} {b : β} :
    (m >>= k) = .ok b ↔ m = .ok () ∧ k () = .ok b := by
  cases m <;> simp [bind, Except.bind]

/-! ## Checked conversions -/

theorem natToU32Checked_ok_iff (n : Nat) (label : String) (v : UInt32) :
    natToU32Checked n label = .ok v ↔ n ≤ maxU32Nat ∧ v = n.toUInt32 := by
  unfold natToU32Checked
  by_cases h : n > maxU32Nat <;> simp [h, eq_comm] <;> omega

theorem natToU32Checked_of_le {n : Nat} (h : n ≤ maxU32Nat) (label : String) :
    natToU32Checked n label = .ok n.toUInt32 :=
  (natToU32Checked_ok_iff n label _).mpr ⟨h, rfl⟩

theorem except_ite_err_ok_iff {α : Type} {c : Prop} [Decidable c] {e : String}
    {x : Except String α} {b : α} :
    ((if c then Except.error e else x) = Except.ok b) ↔ ¬ c ∧ x = Except.ok b := by
  by_cases hc : c <;> simp [hc]

theorem natToU32Checked_of_gt {n : Nat} (h : n > maxU32Nat) (label : String) :
    natToU32Checked n label =
      .error s!"{label}: value {n} overflows UInt32 (max {maxU32Nat})" := by
  simp [natToU32Checked, h]

theorem natToU32Checked_bind_ok_iff {β : Type} (n : Nat) (label : String) (f : UInt32 → Except String β)
    (b : β) : (natToU32Checked n label >>= f) = .ok b ↔ n ≤ maxU32Nat ∧ f n.toUInt32 = .ok b := by
  unfold natToU32Checked
  by_cases h : n > maxU32Nat <;> simp [h, bind, Except.bind] <;> omega

theorem natToU64Checked_bind_ok_iff {β : Type} (n : Nat) (label : String) (f : UInt64 → Except String β)
    (b : β) : (natToU64Checked n label >>= f) = .ok b ↔ n ≤ maxU64Nat ∧ f n.toUInt64 = .ok b := by
  unfold natToU64Checked
  by_cases h : n > maxU64Nat <;> simp [h, bind, Except.bind] <;> omega

/-! ## PE register words -/

/-- Evaluates `encodeWord` on a concrete layout to its range checks and its result word. -/
macro "encode_word_iff" lay:ident : tactic =>
  `(tactic| (
    simp (decide := true) [encodeWord, validateWordLayout, $lay:ident, validateWordLayoutFields,
      BitField.mask, BitField.maskNat, validateEncodeValues, encodeWordFields, List.find?, bind,
      Except.bind, except_ite_err_ok_iff]))

theorem encodeWord_dim16 (name : String) (v w : UInt32) :
    encodeWord (dim16Layout name) #[("val", v)] = .ok w ↔ v.toNat < 65536 ∧ v = w := by
  encode_word_iff dim16Layout

theorem encodeWord_peTile (k m w : UInt32) :
    encodeWord peTileLayout #[("k", k), ("m", m)] = .ok w ↔
      k.toNat < 16 ∧ m.toNat < 16 ∧ k ||| m <<< 4 = w := by
  encode_word_iff peTileLayout

/-- `peCommon` mode of a one-source or two-source elementwise task. -/
def peCommonWord (twoSrc : Bool) : UInt32 := if twoSrc then peCommonTwoSrcValue else peCommonOneSrcValue

@[simp, pe_blocks] theorem peCommonWord_false : peCommonWord false = peCommonOneSrcValue := rfl
@[simp, pe_blocks] theorem peCommonWord_true : peCommonWord true = peCommonTwoSrcValue := rfl

theorem encodeWord_peCommon_oneSrc :
    encodeWord peCommonLayout #[("mode", peCommonOneSrcValue)] = .ok (peCommonWord false) := by
  encode_word_iff peCommonLayout

theorem encodeWord_peCommon_twoSrc :
    encodeWord peCommonLayout #[("mode", peCommonTwoSrcValue)] = .ok (peCommonWord true) := by
  encode_word_iff peCommonLayout

/-- A broadcast flag of `peBcast`: set when the source size differs from the output size. -/
def peBcastFlag (src out : Nat) : UInt32 := if src != out then 1 else 0

theorem encodeWord_peBcast (a b c d e f w : UInt32) :
    encodeWord peBcastLayout
        #[("src1W", a), ("src1H", b), ("src1C", c), ("src2W", d), ("src2H", e), ("src2C", f)] = .ok w ↔
      a.toNat < 2 ∧ b.toNat < 2 ∧ c.toNat < 2 ∧ d.toNat < 2 ∧ e.toNat < 2 ∧ f.toNat < 2 ∧
      a ||| b <<< 1 ||| c <<< 3 ||| d <<< 4 ||| e <<< 5 ||| f <<< 7 = w := by
  encode_word_iff peBcastLayout

theorem peBcastFlag_lt (src out : Nat) : (peBcastFlag src out).toNat < 2 := by
  unfold peBcastFlag
  split <;> decide

/-- `src1Cfg` of a DMA-fed `P = 1` source port. -/
def peSrc1CfgWord : UInt32 := 0x00500172

/-- `resCfg` of a DMA-drained `P = 1` result port: bit 3 is the direct flag. -/
def peResCfgWord (direct : Bool) : UInt32 := if direct then 0x0050017a else 0x00500172

/-- `resDep` of a first task: the target's dependency code, bit 24 is the direct flag. -/
def peResDepWord (target : Target) (direct : Bool) : UInt32 :=
  resDepCode target ||| (if direct then 0x01000000 else 0)

theorem encodeWord_src1Cfg :
    encodeWord src1CfgLayout #[("mode", 2), ("P", 1)] = .ok peSrc1CfgWord := by
  encode_word_iff src1CfgLayout

theorem encodeWord_resCfg (direct : Bool) :
    encodeWord resCfgLayout #[("mode", 2), ("direct", if direct then 1 else 0), ("P", 1)] =
      .ok (peResCfgWord direct) := by
  cases direct <;> encode_word_iff resCfgLayout <;> rfl

theorem encodeWord_srcFmt (name : String) :
    encodeWord (dmaFmtLayout name) #[("format", 0x002031), ("P", 1)] = .ok srcFmtWordP1 := by
  encode_word_iff dmaFmtLayout

theorem encodeWord_resFmt (name : String) :
    encodeWord (dmaFmtLayout name) #[("format", 0x302031), ("P", 1)] = .ok resFmtWordP1 := by
  encode_word_iff dmaFmtLayout

theorem encodeWord_out2_task0 :
    encodeWord out2Layout #[("form", 0xe0), ("task", (0 : Nat).toUInt32)] = .ok out2FormValue := by
  encode_word_iff out2Layout

theorem encodeWord_src1Dep_task0 :
    encodeWord src1DepLayout #[("code", 0x21), ("task", (0 : Nat).toUInt32)] = .ok srcDepCodeDma := by
  encode_word_iff src1DepLayout

theorem encodeWord_resDep_task0 (target : Target) (direct : Bool) :
    encodeWord resDepLayout #[("code", resDepCode target), ("task", (0 : Nat).toUInt32),
      ("direct", if direct then 1 else 0)] = .ok (peResDepWord target direct) := by
  cases target <;> cases direct <;> encode_word_iff resDepLayout <;> rfl

/-! ## Task header words -/

theorem encodeWord_taskHeader0_task0 (n w : UInt32) :
    encodeWord taskHeader0Layout #[("taskId", (0 : Nat).toUInt32), ("taskWords", n)] = .ok w ↔
      n.toNat < 2048 ∧ n <<< 16 = w := by
  encode_word_iff taskHeader0Layout

theorem encodeWord_taskHeader2_single :
    encodeWord taskHeader2Layout #[("firstFlags", taskHeader2FirstFlags), ("lastFlag", 1)] =
      .ok taskHeaderWord2Const := by
  encode_word_iff taskHeader2Layout

/-- `header[8]` of a single PE task: `active = 1`, `isLast = 1`, `ene = 0`. -/
def peHeader8Word : UInt32 := 0x00000009

theorem encodeWord_taskHeader8_single_pe :
    encodeWord taskHeader8MultiLayout #[("active", 1), ("isLast", 1), ("ene", (0 : Nat).toUInt32)] =
      .ok peHeader8Word := by
  encode_word_iff taskHeader8MultiLayout

/-- The 9-word header of a single PE task (`taskId = 0`, first and last, `ene = 0`) whose
    word-count field is `nWords`. -/
def peTaskHeader (target : Target) (nWords : Nat) : Array UInt32 :=
  #[nWords.toUInt32 <<< 16, 0, taskHeaderWord2Const, 0, taskHeaderWord4Multi target true true, 0, 0, 0,
    peHeader8Word]

/-- `encodeTaskHeaderMulti` for a single PE task succeeds exactly for `9..0x7ff` words and
    returns `peTaskHeader`. -/
theorem encodeTaskHeaderMulti_single_pe (target : Target) (n : Nat) (hdr : Array UInt32) :
    encodeTaskHeaderMulti target 0 n 0 true true 0 none none = .ok hdr ↔
      9 ≤ n ∧ n ≤ 0x7ff ∧ hdr = peTaskHeader target n := by
  unfold encodeTaskHeaderMulti
  simp only [except_if_throw_ok_iff, natToU32Checked_bind_ok_iff]
  by_cases hn : 9 ≤ n ∧ n ≤ 0x7ff
  · have h0 := (encodeWord_taskHeader0_task0 n.toUInt32 _).mpr
      ⟨by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega, rfl⟩
    simp only [h0, encodeWord_taskHeader2_single, encodeWord_taskHeader8_single_pe, hwx_ok_bind, ↓reduceIte,
      Option.getD_none, pure, Except.pure, Except.ok.injEq, peTaskHeader]
    refine ⟨fun h => ⟨hn.1, hn.2, h.2.2.2.2.2.2.symm⟩, fun h => ⟨by omega, by omega, ?_,
      by unfold maxU32Nat; omega, by unfold maxU32Nat; omega, by unfold maxU32Nat; omega, h.2.2.symm⟩⟩
    simp
    omega
  · refine ⟨fun h => absurd ?_ hn, fun h => absurd ⟨h.1, h.2.1⟩ hn⟩
    have hr := h.2.2.1
    simp at hr
    omega

end Vane.Proofs.Core
