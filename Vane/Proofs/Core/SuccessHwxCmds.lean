import Vane.Proofs.Core.EmitSingle
import Vane.Proofs.Core.PeLower

/-!
# Success of the HWX load-command encoders

`Vane.Hwx.emitHwx` builds its load commands with a handful of small encoders. The container round
trip (`Vane/Proofs/Hwx`) analyses what a *successful* encoder call produced; this file supplies
the other direction: each encoder succeeds on ASCII names of legal length, and the commands it
returns have the stated sizes.

* `AsciiName` is the byte condition `validateAsciiNonNul` checks; it is decidable, so for a
  literal name it is discharged by `decide`.
* `put32_step`, `put64_step`, `putBytes_step` (tactics `p32`, `p64`, `pbytes`) step through a chain of in-place writes that keeps
  the buffer size.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Proofs.HwxRoundTrip

/-! ## ASCII names -/

/-- Every UTF-8 byte of `s` is a non-NUL ASCII byte: the condition `validateAsciiNonNul` checks. -/
def AsciiName (s : String) : Prop :=
  ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80

instance (s : String) : Decidable (AsciiName s) := by
  unfold AsciiName; infer_instance

theorem validateAsciiNonNul_ok (s lbl : String) (h : AsciiName s) :
    validateAsciiNonNul s lbl = .ok s.toUTF8 := by
  unfold validateAsciiNonNul
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  rw [except_forIn_range_unit_ok 0 s.toUTF8.size _ (fun i _ hi => by
    have ⟨hNe, hLt⟩ := h i (by omega)
    have hCond : (s.toUTF8.get! i == 0 || decide (s.toUTF8.get! i ≥ 0x80)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨hNe, Nat.not_le.mpr hLt⟩
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
  rfl

theorem encodeFixedAscii_ok (s : String) (width : Nat) (lbl : String) (h : AsciiName s)
    (hlt : s.toUTF8.size < width) :
    encodeFixedAscii s width lbl = .ok (pushZeros s.toUTF8 (width - s.toUTF8.size)) := by
  unfold encodeFixedAscii
  have hw : (width == 0) = false := by simp; omega
  simp only [hw, Bool.false_eq_true, ↓reduceIte, validateAsciiNonNul_ok s lbl h, hwx_ok_bind,
    show ¬ (s.toUTF8.size ≥ width) by omega]
  rfl

/-! ## Segment, section, buffer-reference and identifier commands -/

theorem segHeaderSpec_ex (segName : String) (vmaddr vmsize fileoff filesize : UInt64)
    (prot nsects flags : UInt32) (h : AsciiName segName) (hlt : segName.toUTF8.size < 16) :
    ∃ b, segHeaderSpec segName vmaddr vmsize fileoff filesize prot nsects flags = .ok b ∧ b.size = 72 := by
  have hEx : ∃ b, segHeaderSpec segName vmaddr vmsize fileoff filesize prot nsects flags = .ok b := by
    simp only [segHeaderSpec, encodeFixedAscii_ok segName 16 _ h hlt, hwx_ok_bind]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx
  exact ⟨b, hb, (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hb).1⟩

theorem sectHeaderSpec_ex (sectName segName : String) (addr size : UInt64)
    (offset align reloff nreloc flags : UInt32) (h1 : AsciiName sectName) (hlt1 : sectName.toUTF8.size < 16)
    (h2 : AsciiName segName) (hlt2 : segName.toUTF8.size < 16) :
    ∃ b, sectHeaderSpec sectName segName addr size offset align reloff nreloc flags = .ok b ∧ b.size = 80 := by
  have hEx : ∃ b, sectHeaderSpec sectName segName addr size offset align reloff nreloc flags = .ok b := by
    simp only [sectHeaderSpec, encodeFixedAscii_ok sectName 16 _ h1 hlt1, encodeFixedAscii_ok segName 16 _ h2 hlt2,
      hwx_ok_bind]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx
  exact ⟨b, hb, (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hb).1⟩

theorem bufRefSpec_ex (addr : UInt64) (shortName : String) (h : AsciiName shortName)
    (h1 : 1 ≤ shortName.toUTF8.size) (h7 : shortName.toUTF8.size ≤ 7) :
    ∃ b, bufRefSpec addr shortName = .ok b ∧ b.size = 32 := by
  have hLen : (decide (shortName.toUTF8.size < 1) || decide (shortName.toUTF8.size > 7)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hEx : ∃ b, bufRefSpec addr shortName = .ok b := by
    simp only [bufRefSpec, validateAsciiNonNul_ok shortName _ h, encodeFixedAscii_ok shortName 8 _ h (by omega),
      hwx_ok_bind, hLen, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx
  exact ⟨b, hb, (bufRefSpec_ok _ _ _ hb).1⟩

/-! ## Chains of in-place writes -/

/-- `b.size = n`, kept behind a definition so that the size facts of the intermediate buffers of
    a write chain do not accumulate as arithmetic hypotheses for `omega`. -/
def HasSize (b : ByteArray) (n : Nat) : Prop := b.size = n

theorem put32_step {n : Nat} {bs : ByteArray} {off : Nat} {v : UInt32}
    {k : ByteArray → Except String ByteArray} (hs : HasSize bs n) (h : off + 4 ≤ n)
    (hk : ∀ b, HasSize b n → ∃ r, k b = .ok r) :
    ∃ r, (putU32LE bs off v >>= k) = .ok r := by
  obtain ⟨b, hb, hbs, _⟩ := putU32LE_ok bs off v (by unfold HasSize at hs; omega)
  rw [hb]; exact hk b (hbs.trans hs)

theorem put64_step {n : Nat} {bs : ByteArray} {off : Nat} {v : UInt64}
    {k : ByteArray → Except String ByteArray} (hs : HasSize bs n) (h : off + 8 ≤ n)
    (hk : ∀ b, HasSize b n → ∃ r, k b = .ok r) :
    ∃ r, (putU64LE bs off v >>= k) = .ok r := by
  obtain ⟨b, hb, hbs, _⟩ := putU64LE_ok bs off v (by unfold HasSize at hs; omega)
  rw [hb]; exact hk b (hbs.trans hs)

theorem putBytes_step {n : Nat} {bs src : ByteArray} {off : Nat}
    {k : ByteArray → Except String ByteArray} (hs : HasSize bs n) (h : off + src.size ≤ n)
    (hk : ∀ b, HasSize b n → ∃ r, k b = .ok r) :
    ∃ r, (putBytes bs off src >>= k) = .ok r := by
  obtain ⟨b, hb, hbs, _⟩ := putBytes_ok bs off src (by unfold HasSize at hs; omega)
  rw [hb]; exact hk b (hbs.trans hs)

/-- One `putU32LE` step of a chain of in-place writes; the bound is closed by `omega`. -/
macro "p32" : tactic => `(tactic| refine put32_step (by assumption) (by omega) (fun _ _ => ?_))
/-- One `putU64LE` step of a chain of in-place writes. -/
macro "p64" : tactic => `(tactic| refine put64_step (by assumption) (by omega) (fun _ _ => ?_))
/-- One `putBytes` step of a chain of in-place writes. -/
macro "pbytes" : tactic => `(tactic| refine putBytes_step (by assumption) (by omega) (fun _ _ => ?_))

theorem alignUp_le_add (n a : Nat) (ha : 0 < a) : alignUp n a ≤ n + a :=
  Nat.le_of_lt (alignUp_lt_add n a ha)

theorem identCmdSpec_ex (ident : String) (h : AsciiName ident) (hlen : ident.toUTF8.size ≤ 4079) :
    ∃ b, identCmdSpec ident = .ok b ∧ b.size ≤ 4096 := by
  have hGe := Vane.Proofs.alignUp_ge (8 + ident.toUTF8.size + 1) 8
  have hLe := alignUp_le_add (8 + ident.toUTF8.size + 1) 8 (by omega)
  have hMod := alignUp_dvd_local (8 + ident.toUTF8.size + 1) 8 (by omega)
  have hEx : ∃ b, identCmdSpec ident = .ok b := by
    unfold identCmdSpec
    simp only [validateAsciiNonNul_ok ident _ h, hwx_ok_bind]
    generalize alignUp (8 + ident.toUTF8.size + 1) 8 = cs at hGe hLe hMod
    have hc : ¬ (cs ≤ 8 ∨ cs > 4096) := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, hc, ↓reduceIte]
    have hz : HasSize (zeroBytes cs) cs := ba_size_zeroBytes cs
    p32; p32; pbytes
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx
  exact ⟨b, hb, (identCmdSpec_ok _ _ hb).2.1⟩

/-! ## Tensor descriptors -/

theorem buildTensorDescriptor_ex (dir : SurfaceDirection) (n c h w : UInt32) (bs ps rs : UInt64)
    (symName shortName : String) (hSym : AsciiName symName) (hShort : AsciiName shortName)
    (hSym1 : 1 ≤ symName.toUTF8.size) (hSym255 : symName.toUTF8.size ≤ 255)
    (hSh1 : 1 ≤ shortName.toUTF8.size) (hSh7 : shortName.toUTF8.size ≤ 7) :
    ∃ b, buildTensorDescriptor dir n c h w bs ps rs symName shortName none = .ok b ∧ b.size ≤ 0x4000 := by
  have hEx : ∃ b, buildTensorDescriptor dir n c h w bs ps rs symName shortName none = .ok b := by
    unfold buildTensorDescriptor
    have hc1 : ¬ (symName.toUTF8.size < 1 ∨ symName.toUTF8.size > 255) := by omega
    have hc2 : ¬ (shortName.toUTF8.size < 1 ∨ shortName.toUTF8.size > 7) := by omega
    have hGe := Vane.Proofs.alignUp_ge (0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1) 8
    have hLe := alignUp_le_add (0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1) 8 (by omega)
    have hMod := alignUp_dvd_local (0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1) 8 (by omega)
    have hMain : "main".toUTF8.size = 4 := by decide
    simp only [validateAsciiNonNul_ok symName _ hSym, validateAsciiNonNul_ok shortName _ hShort, hwx_ok_bind,
      Bool.or_eq_true, decide_eq_true_eq, hc1, hc2, ↓reduceIte, Option.getD_none]
    generalize alignUp (0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1) 8 = al at hGe hLe hMod
    have hcs : ¬ ((max 0xd48 al < 0xd48 ∨ max 0xd48 al > 0x4000) ∨ (max 0xd48 al % 8 != 0) = true) := by
      simp only [bne_iff_ne, ne_eq]; omega
    have hcs2 : ¬ (0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1 > max 0xd48 al) := by omega
    simp only [hcs, hcs2, ↓reduceIte]
    have hCs : 0xd48 ≤ max 0xd48 al := Nat.le_max_left _ _
    have hStr : 0xd3d + symName.toUTF8.size + 1 + shortName.toUTF8.size + 1 ≤ max 0xd48 al := by omega
    generalize max 0xd48 al = cs at hCs hStr
    generalize "main".toUTF8 = mainBytes at hMain
    have hz : HasSize (zeroBytes cs) cs := ba_size_zeroBytes cs
    iterate 15 p32
    iterate 5 p64
    p32; p32; p64; pbytes; pbytes; pbytes
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx
  exact ⟨b, hb, (buildTensorDescriptor_spec _ _ _ _ _ _ _ _ _ _ _ hb).2.1⟩

end Vane.Proofs.Core
