import Vane.Proofs.C5HwxCmdSteps
import Vane.Proofs.C5HwxTail

/-!
# Sub-Milestone C5b — Everything after the load-command loop of `validateHwx` (generic-copy form)
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

section Post
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (brAddr : BR → UInt64) (brShort : BR → String)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)

/-- Dispatch lemma: `postLoopG` evaluates to the tail's result once all its sub-computations are known. -/
theorem postLoopG_eval (bs : ByteArray) (target : Target) (prof : TargetProfile) (cmdEnd : Nat)
    (s : CS BR TD SS) (textSec constSec : SectionInfo) (symoff nsyms stroff strsize : UInt32) (ic oc : Nat)
    (X : Array String) (Y : Array String × Array String) (VS : Array ValidatedSurface) (info : HwxInfo)
    (hCur : s.cursor = cmdEnd) (hPZ : s.pageZeroCount = 1) (hTC : s.textCount = 1)
    (hTS : s.textSection? = some textSec) (hCS : s.constSection? = some constSec)
    (hFl : s.textSegFlags = (if s.scratchSection?.isSome then 4 else 0))
    (hSS1 : 2 ≤ s.surfaceSegs.size) (hSS2 : s.surfaceSegs.size ≤ 4)
    (hProt : forIn (m := Except String) s.surfaceSegs (0, 0) (protBodyG ssProt) = .ok (ic, oc))
    (hic : 1 ≤ ic) (hoc : oc = 1)
    (hNG : s.totalNonGuardVm ≤ maxTotalNonGuardVmSize)
    (hSym : s.symtab? = some (symoff, nsyms, stroff, strsize))
    (hns1 : 1 ≤ nsyms.toNat) (hns2 : nsyms.toNat ≤ maxSymtabSyms)
    (hss1 : 1 ≤ strsize.toNat) (hss2 : strsize.toNat ≤ maxStrtabSize)
    (hD1 : checkRangesDisjoint s.vmRanges "segment VM" = .ok ())
    (hD2 : checkRangesDisjoint s.sectVmRanges "section VM" = .ok ())
    (hD3 : checkRangesDisjoint ((s.fileRanges.push { label := "symtab", start := symoff.toNat, size := nsyms.toNat * 16 }).push
      { label := "strtab", start := stroff.toNat, size := strsize.toNat }) "file range" cmdEnd (some bs.size) = .ok ())
    (hBR : s.bufRefs.size = s.surfaceSegs.size) (hTDsz : s.tensorDescs.size = s.surfaceSegs.size)
    (hBuf : forIn (m := Except String) [:s.surfaceSegs.size] (#[] : Array String)
      (bufBodyG iBR iSS brAddr brShort ssSect s.bufRefs s.surfaceSegs) = .ok X)
    (hTd : forIn (m := Except String) s.tensorDescs ((#[] : Array String), (#[] : Array String))
      (tdBodyG tdSym tdShort) = .ok Y)
    (hVal : forIn (m := Except String) [:s.surfaceSegs.size] (#[] : Array ValidatedSurface)
      (valBodyG iBR iSS brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9
        s.bufRefs s.surfaceSegs s.tensorDescs) = .ok VS)
    (hTail : tailG bs target prof symoff nsyms stroff strsize s.allSections VS textSec constSec s.kernSection?
      s.scratchSection? s.scratchVmSize? s.progDescLoc? s.scratchSection?.isSome s.ident? s.noteVer? = .ok info) :
    postLoopG iBR iSS brAddr brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9
      bs target prof cmdEnd s.tup = .ok info := by
  subst hoc
  have hic' : ¬ (ic < 1) := by omega
  have hNG' : ¬ (s.totalNonGuardVm > maxTotalNonGuardVmSize) := by omega
  have hSS1' : ¬ (s.surfaceSegs.size < 2) := by omega
  have hSS2' : ¬ (s.surfaceSegs.size > 4) := by omega
  have hns1' : ¬ (nsyms < 1) := fun h => by have : nsyms.toNat < (1 : UInt32).toNat := h; simp at this; omega
  have hss1' : ¬ (strsize < 1) := fun h => by have : strsize.toNat < (1 : UInt32).toNat := h; simp at this; omega
  have hns2' : ¬ (nsyms.toNat > maxSymtabSyms) := by omega
  have hss2' : ¬ (strsize.toNat > maxStrtabSize) := by omega
  simp only [postLoopG, CS.tup, hCur, hPZ, hTC, hTS, hCS, hProt, hSym, hD1, hD2, hD3, hBR, hTDsz, hBuf, hTd, hVal,
    hTail, hic', hNG', hSS1', hSS2', hns1', hss1', hns2', hss2', Option.get!_some, bne_self_eq_false,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hFl]
  cases s.scratchSection?.isSome <;> rfl

end Post

end Vane.Proofs.C5HwxRoundTrip
