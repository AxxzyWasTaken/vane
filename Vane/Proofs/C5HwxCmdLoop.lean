import Vane.Proofs.C5HwxCmdSteps

/-!
# Sub-Milestone C5b — The `validateHwx` load-command loop over an `emitHwx` container

Chains the single-iteration lemmas of `C5HwxCmdSteps` along the exact load-command sequence recorded in
`HwxLayout` (`__PAGEZERO`, `__DATA`?, `__TEXT`, `__KERN_0`?, `__FVMLIB`×k, `LC_SYMTAB`, `LC_BUFREF`×k,
tensor descriptors ×k, program descriptor, `LC_IDENT`?, `LC_NOTE`?).
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

/-- Label-free abstraction of the loop state: ranges are kept as `(start, size)` lists. -/
structure AS (BR TD SS : Type) where
  cursor : Nat
  segCount : Nat
  nonGuardCount : Nat
  totalNonGuardVm : Nat
  allSections : Array SectionInfo
  vmRanges : List (Nat × Nat)
  sectVmRanges : List (Nat × Nat)
  fileRanges : List (Nat × Nat)
  pageZeroCount : Nat
  dataCount : Nat
  textCount : Nat
  kernCount : Nat
  textSegFlags : UInt32
  textSection? : Option SectionInfo
  constSection? : Option SectionInfo
  kernSection? : Option SectionInfo
  scratchSection? : Option SectionInfo
  scratchVmSize? : Option UInt64
  surfaceSegs : Array SS
  symtab? : Option (UInt32 × UInt32 × UInt32 × UInt32)
  bufRefs : Array BR
  tensorDescs : Array TD
  progDescLoc? : Option (Nat × Nat)
  ident? : Option String
  noteVer? : Option UInt32

def rangePairs (rs : Array ByteRange) : List (Nat × Nat) := rs.toList.map (fun r => (r.start, r.size))

theorem rangePairs_push (rs : Array ByteRange) (r : ByteRange) :
    rangePairs (rs.push r) = rangePairs rs ++ [(r.start, r.size)] := by
  simp [rangePairs]

def CS.erase {BR TD SS : Type} (s : CS BR TD SS) : AS BR TD SS :=
  { cursor := s.cursor, segCount := s.segCount, nonGuardCount := s.nonGuardCount,
    totalNonGuardVm := s.totalNonGuardVm, allSections := s.allSections, vmRanges := rangePairs s.vmRanges,
    sectVmRanges := rangePairs s.sectVmRanges, fileRanges := rangePairs s.fileRanges,
    pageZeroCount := s.pageZeroCount, dataCount := s.dataCount, textCount := s.textCount,
    kernCount := s.kernCount, textSegFlags := s.textSegFlags, textSection? := s.textSection?,
    constSection? := s.constSection?, kernSection? := s.kernSection?, scratchSection? := s.scratchSection?,
    scratchVmSize? := s.scratchVmSize?, surfaceSegs := s.surfaceSegs, symtab? := s.symtab?,
    bufRefs := s.bufRefs, tensorDescs := s.tensorDescs, progDescLoc? := s.progDescLoc?,
    ident? := s.ident?, noteVer? := s.noteVer? }

/-- A block of `len` loop iterations starting at index `ci` transforms abstract state `a` into `a'`. -/
def Phase {BR TD SS : Type} (f : Nat → CmdStateG BR TD SS → Except String (ForInStep (CmdStateG BR TD SS)))
    (ci len : Nat) (a a' : AS BR TD SS) : Prop :=
  ∀ s : CS BR TD SS, s.erase = a → ∃ s' : CS BR TD SS, ForInRangeYields f ci len s.tup s'.tup ∧ s'.erase = a'

theorem phase_comp {BR TD SS : Type} {f : Nat → CmdStateG BR TD SS → Except String (ForInStep (CmdStateG BR TD SS))}
    {ci l1 l2 : Nat} {a a' a'' : AS BR TD SS}
    (h1 : Phase f ci l1 a a') (h2 : Phase f (ci + l1) l2 a' a'') : Phase f ci (l1 + l2) a a'' := by
  intro s hs
  obtain ⟨s1, hY1, he1⟩ := h1 s hs
  obtain ⟨s2, hY2, he2⟩ := h2 s1 he1
  exact ⟨s2, forInRangeYields_append hY1 hY2, he2⟩

theorem phase_zero {BR TD SS : Type} {f : Nat → CmdStateG BR TD SS → Except String (ForInStep (CmdStateG BR TD SS))}
    (ci : Nat) (a : AS BR TD SS) : Phase f ci 0 a a :=
  fun s hs => ⟨s, forInRangeYields_zero ci s.tup, hs⟩

theorem phase_one {BR TD SS : Type} {f : Nat → CmdStateG BR TD SS → Except String (ForInStep (CmdStateG BR TD SS))}
    {ci : Nat} {a a' : AS BR TD SS}
    (h : ∀ s : CS BR TD SS, s.erase = a → ∃ s' : CS BR TD SS, f ci s.tup = .ok (.yield s'.tup) ∧ s'.erase = a') :
    Phase f ci 1 a a' := by
  intro s hs
  obtain ⟨s', hf, he⟩ := h s hs
  exact ⟨s', forInRangeYields_one hf, he⟩

/-- Load-command offsets recorded by `HwxLayout`, in closed form. -/
theorem hwxLayout_cmd_offsets (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) :
    L.pzOff = 32 ∧ L.dataOff = 104 ∧
    L.textCmdOff = 104 + (if prog.scratch.isSome then 152 else 0) ∧
    L.kernCmdOff = L.textCmdOff + 232 ∧
    L.symtabCmdOff = L.kernCmdOff + (if prog.kernel.isSome then 152 else 0) + 152 * prog.surfaces.size ∧
    L.progDescOff = L.symtabCmdOff + 24 + 32 * prog.surfaces.size +
      ((List.range' 0 prog.surfaces.size).map (fun j => L.tensorDescCmds[j]!.size)).sum ∧
    L.identOff = L.progDescOff + L.progDesc.size ∧
    L.identOff ≤ L.noteOff ∧ L.noteOff ≤ L.headerEnd ∧
    L.progDesc.size = (if prog.scratch.isSome then progDescScratchSize else progDescLinearSize) ∧
    104 ≤ L.textCmdOff ∧ L.kernCmdOff + 152 * prog.surfaces.size ≤ L.symtabCmdOff ∧
    L.symtabCmdOff + 24 + 32 * prog.surfaces.size ≤ L.progDescOff ∧
    L.progDescOff + L.progDesc.size ≤ L.headerEnd := by
  have hP := L.hCmdPlacement
  have hPd := hwxLayout_progDesc_reads prog bs L
  have hTextOff : L.textCmdOff = 104 + (if prog.scratch.isSome then 152 else 0) := by
    have hD := hP.2.2.2.1; unfold DataCmdPlacement at hD
    have hDO : L.dataOff = 104 := by rw [hP.2.2.1, hP.1]
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;>
      simp [h1, h2, h3] at hD ⊢ <;> omega
  have hIdPl := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNtPl := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hIdLe : L.identOff ≤ L.noteOff := by
    unfold OptChunkOffSpec at hIdPl
    cases hI : L.identCmd? <;> simp [hI] at hIdPl <;> omega
  have hNtLe : L.noteOff ≤ L.headerEnd := by
    unfold OptChunkOffSpec at hNtPl
    cases hN : L.noteCmd? <;> simp [hN] at hNtPl <;> omega
  exact ⟨hP.1, by rw [hP.2.2.1, hP.1], hTextOff, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hIdLe, hNtLe, hPd.1,
    by rw [hTextOff]; split <;> omega,
    by rw [hP.2.2.2.2.2.2.2.2.1]; split <;> omega,
    by rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega, hPd.2.2.1⟩

/-- `__DATA,__bss` section record. -/
def bssSec (n : Nat) (scAddr scSize : UInt64) : SectionInfo :=
  SectionInfo.mk (n + 1) "__bss" "__DATA" scAddr scSize 0 14 0 0 0x25

def dataUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  match prog.scratch, L.scratchVmSize?, L.scratchVmAddr? with
  | some sc, some scVm, some scAddr =>
    { a with cursor := a.cursor + 152, segCount := a.segCount + 1, nonGuardCount := a.nonGuardCount + 1,
             totalNonGuardVm := a.totalNonGuardVm + alignUp scVm.toNat pageSize,
             allSections := a.allSections.push (bssSec a.allSections.size scAddr sc.size),
             vmRanges := a.vmRanges ++ [(scAddr.toNat, scVm.toNat)],
             sectVmRanges := a.sectVmRanges ++ [(scAddr.toNat, sc.size.toNat)],
             dataCount := 1, scratchSection? := some (bssSec a.allSections.size scAddr sc.size),
             scratchVmSize? := some scVm }
  | _, _, _ => a

def textSecOf (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (n : Nat) : SectionInfo :=
  SectionInfo.mk (n + 1) "__text" "__TEXT" L.textVmAddr L.encText.bytes.size.toUInt64 L.textFileOff.toUInt32 4
    L.reloff.toUInt32 prog.relocations.size.toUInt32 (if prog.relocations.isEmpty then 0x28 else 0x128)

def constSecOf (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (n : Nat) : SectionInfo :=
  SectionInfo.mk (n + 2) "__const" "__TEXT" L.constVmAddr prog.constants.size.toUInt64
    (L.textFileOff + L.constRelOff).toUInt32 6 0 0 0x26

def relocRanges (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) : List (Nat × Nat) :=
  if prog.relocations.isEmpty then [] else [(L.reloff, prog.relocations.size * 8)]

def textUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  { a with cursor := a.cursor + 232, segCount := a.segCount + 1, nonGuardCount := a.nonGuardCount + 1,
           totalNonGuardVm := a.totalNonGuardVm + alignUp L.textVmSize pageSize,
           allSections := (a.allSections.push (textSecOf prog bs L a.allSections.size)).push
             (constSecOf prog bs L a.allSections.size),
           vmRanges := a.vmRanges ++ [(L.textVmAddr.toNat, L.textVmSize)],
           sectVmRanges := a.sectVmRanges ++ [(L.textVmAddr.toNat, L.encText.bytes.size),
             (L.constVmAddr.toNat, prog.constants.size)],
           fileRanges := a.fileRanges ++ [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L,
           textCount := 1, textSegFlags := (if prog.scratch.isSome then 4 else 0),
           textSection? := some (textSecOf prog bs L a.allSections.size),
           constSection? := some (constSecOf prog bs L a.allSections.size) }

def kernSecOf (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (n : Nat) (kAddr : UInt64)
    (kb : ByteArray) : SectionInfo :=
  SectionInfo.mk (n + 1) "__kern_0" "__KERN_0" kAddr kb.size.toUInt64 L.kernFileOff.toUInt32 6 0 0 0x26

def kernUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  match prog.kernel, L.kernVmAddr? with
  | some kb, some kAddr =>
    { a with cursor := a.cursor + 152, segCount := a.segCount + 1, nonGuardCount := a.nonGuardCount + 1,
             totalNonGuardVm := a.totalNonGuardVm + alignUp L.kernVmSize pageSize,
             allSections := a.allSections.push (kernSecOf prog bs L a.allSections.size kAddr kb),
             vmRanges := a.vmRanges ++ [(kAddr.toNat, L.kernVmSize)],
             sectVmRanges := a.sectVmRanges ++ [(kAddr.toNat, kb.size)],
             fileRanges := a.fileRanges ++ [(L.kernFileOff, kb.size)],
             kernCount := 1, kernSection? := some (kernSecOf prog bs L a.allSections.size kAddr kb) }
  | _, _ => a

def fvmSectName : SurfaceDirection → String
  | .input => "__const"
  | .output => "__data"

def fvmSectFlags : SurfaceDirection → UInt32
  | .input => 0x21
  | .output => 0x23

def surfSecOf (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (n i : Nat) : SectionInfo :=
  SectionInfo.mk (n + 1) (fvmSectName prog.surfaces[i]!.direction) "__FVMLIB" L.surfVmAddrs[i]! L.sectSizes[i]!
    0 14 0 0 (fvmSectFlags prog.surfaces[i]!.direction)

def fvmUpd {BR TD SS : Type} (mkSS : UInt32 → UInt64 → SectionInfo → SS) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) (i : Nat) (a : AS BR TD SS) : AS BR TD SS :=
  { a with cursor := a.cursor + 152, segCount := a.segCount + 1, nonGuardCount := a.nonGuardCount + 1,
           totalNonGuardVm := a.totalNonGuardVm + alignUp L.allocSizes[i]!.toNat pageSize,
           allSections := a.allSections.push (surfSecOf prog bs L a.allSections.size i),
           vmRanges := a.vmRanges ++ [(L.surfVmAddrs[i]!.toNat, L.allocSizes[i]!.toNat)],
           sectVmRanges := a.sectVmRanges ++ [(L.surfVmAddrs[i]!.toNat, L.sectSizes[i]!.toNat)],
           surfaceSegs := a.surfaceSegs.push
             (mkSS prog.surfaces[i]!.direction.toUInt32 L.allocSizes[i]! (surfSecOf prog bs L a.allSections.size i)) }

def fvmAll {BR TD SS : Type} (mkSS : UInt32 → UInt64 → SectionInfo → SS) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) : Nat → AS BR TD SS → AS BR TD SS
  | 0, a => a
  | j + 1, a => fvmUpd mkSS prog bs L j (fvmAll mkSS prog bs L j a)

theorem fvmAll_basic {BR TD SS : Type} (mkSS : UInt32 → UInt64 → SectionInfo → SS) (prog : HwxProgram)
    (bs : ByteArray) (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) :
    (fvmAll mkSS prog bs L j a).cursor = a.cursor + 152 * j ∧
    (fvmAll mkSS prog bs L j a).segCount = a.segCount + j ∧
    (fvmAll mkSS prog bs L j a).nonGuardCount = a.nonGuardCount + j ∧
    (fvmAll mkSS prog bs L j a).allSections.size = a.allSections.size + j := by
  induction j with
  | zero => simp [fvmAll]
  | succ j ih => simp only [fvmAll, fvmUpd, Array.size_push]; omega

def symUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  { a with cursor := a.cursor + 24,
           symtab? := some (L.symoff.toUInt32, prog.surfaces.size.toUInt32, L.stroff.toUInt32, L.strtab.size.toUInt32) }

def brAll {BR TD SS : Type} (mkBR : UInt64 → String → BR) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) : Nat → AS BR TD SS → AS BR TD SS
  | 0, a => a
  | j + 1, a =>
    let b := brAll mkBR prog bs L j a
    { b with cursor := b.cursor + 32, bufRefs := b.bufRefs.push (mkBR L.surfVmAddrs[j]! prog.surfaces[j]!.shortName) }

theorem brAll_cursor {BR TD SS : Type} (mkBR : UInt64 → String → BR) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) : (brAll mkBR prog bs L j a).cursor = a.cursor + 32 * j := by
  induction j with
  | zero => simp [brAll]
  | succ j ih => simp only [brAll, ih]; omega

/-- Prefix sums of the tensor descriptor command sizes. -/
def tdPrefix (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (i : Nat) : Nat :=
  ((List.range' 0 i).map (fun j => L.tensorDescCmds[j]!.size)).sum

theorem tdPrefix_succ (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (i : Nat) :
    tdPrefix prog bs L (i + 1) = tdPrefix prog bs L i + L.tensorDescCmds[i]!.size := by
  unfold tdPrefix
  rw [show List.range' 0 (i + 1) = List.range' 0 i ++ [i] by
    have := List.range'_append (s := 0) (m := i) (n := 1) (step := 1); simpa using this.symm]
  simp

def tdAll {BR TD SS : Type}
    (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
      String → String → TD) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) : Nat → AS BR TD SS → AS BR TD SS
  | 0, a => a
  | j + 1, a =>
    let b := tdAll mkTD prog bs L j a
    let sp := prog.surfaces[j]!
    { b with cursor := b.cursor + L.tensorDescCmds[j]!.size,
             tensorDescs := b.tensorDescs.push (mkTD b.cursor L.tensorDescCmds[j]!.size sp.direction sp.n sp.channels
               sp.height sp.width sp.batchStride sp.planeStride sp.rowStride sp.symbolName sp.shortName) }

theorem tdAll_cursor {BR TD SS : Type}
    (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
      String → String → TD) (prog : HwxProgram) (bs : ByteArray)
    (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) :
    (tdAll mkTD prog bs L j a).cursor = a.cursor + tdPrefix prog bs L j := by
  induction j with
  | zero => simp [tdAll, tdPrefix]
  | succ j ih => simp only [tdAll, ih, tdPrefix_succ]; omega

def pdUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  { a with cursor := a.cursor + L.progDesc.size, progDescLoc? := some (L.progDescOff, L.progDesc.size) }

def identUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  match prog.ident, L.identCmd? with
  | some id, some c => { a with cursor := a.cursor + c.size, ident? := some id }
  | _, _ => a

def noteUpd {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) (a : AS BR TD SS) :
    AS BR TD SS :=
  match prog.noteVersion, L.noteCmd? with
  | some v, some _ => { a with cursor := a.cursor + 48, noteVer? := some v }
  | _, _ => a

/-- Initial loop state. -/
def cs0 (BR TD SS : Type) : CS BR TD SS :=
  ⟨32, 0, 0, 0, #[], #[], #[], #[], 0, 0, 0, 0, 0, none, none, none, none, none, #[], none, #[], #[], none, none, none⟩

def pzUpd {BR TD SS : Type} (a : AS BR TD SS) : AS BR TD SS :=
  { a with cursor := 104, segCount := 1, vmRanges := a.vmRanges ++ [(0, pageSize)], pageZeroCount := 1 }

/-- The abstract state after the whole load-command loop. -/
def asFinal {BR TD SS : Type} (mkBR : UInt64 → String → BR)
    (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
      String → String → TD)
    (mkSS : UInt32 → UInt64 → SectionInfo → SS) (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) :
    AS BR TD SS :=
  noteUpd prog bs L (identUpd prog bs L (pdUpd prog bs L (tdAll mkTD prog bs L prog.surfaces.size
    (brAll mkBR prog bs L prog.surfaces.size (symUpd prog bs L (fvmAll mkSS prog bs L prog.surfaces.size
      (kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase))))))))))

theorem fvmAll_keep {BR TD SS : Type} (mkSS : UInt32 → UInt64 → SectionInfo → SS) (prog : HwxProgram)
    (bs : ByteArray) (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) :
    (fvmAll mkSS prog bs L j a).symtab? = a.symtab? ∧ (fvmAll mkSS prog bs L j a).progDescLoc? = a.progDescLoc? ∧
    (fvmAll mkSS prog bs L j a).ident? = a.ident? ∧ (fvmAll mkSS prog bs L j a).noteVer? = a.noteVer? := by
  induction j with
  | zero => simp [fvmAll]
  | succ j ih => simpa [fvmAll, fvmUpd] using ih

theorem brAll_keep {BR TD SS : Type} (mkBR : UInt64 → String → BR) (prog : HwxProgram)
    (bs : ByteArray) (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) :
    (brAll mkBR prog bs L j a).progDescLoc? = a.progDescLoc? ∧
    (brAll mkBR prog bs L j a).ident? = a.ident? ∧ (brAll mkBR prog bs L j a).noteVer? = a.noteVer? := by
  induction j with
  | zero => simp [brAll]
  | succ j ih => simpa [brAll] using ih

theorem tdAll_keep {BR TD SS : Type}
    (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
      String → String → TD) (prog : HwxProgram)
    (bs : ByteArray) (L : HwxLayout prog bs) (j : Nat) (a : AS BR TD SS) :
    (tdAll mkTD prog bs L j a).progDescLoc? = a.progDescLoc? ∧
    (tdAll mkTD prog bs L j a).ident? = a.ident? ∧ (tdAll mkTD prog bs L j a).noteVer? = a.noteVer? := by
  induction j with
  | zero => simp [tdAll]
  | succ j ih => simpa [tdAll] using ih

section Chain
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

theorem phase_pz (a : AS BR TD SS) (hc : a.cursor = 32) (hseg : a.segCount = 0) (hpz : a.pageZeroCount = 0) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) 0 1 a
      { a with cursor := 104, segCount := 1, vmRanges := a.vmRanges ++ [(0, pageSize)], pageZeroCount := 1 } := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hPd := hwxLayout_progDesc_reads prog bs L
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = 32 := by rw [← hc, ← hs]; rfl
  have hseg' : s.segCount = 0 := by rw [← hseg, ← hs]; rfl
  have hpz' : s.pageZeroCount = 0 := by rw [← hpz, ← hs]; rfl
  obtain ⟨c, hSpec, hC⟩ := L.hCmdPlacement.2.1
  rw [hO.1, ← hc'] at hC
  obtain ⟨lbl, hStep⟩ := cmdBody_pageZero mkBR mkTD mkSS bs L.headerEnd prog.target.profile 0 s
    (segReads_of_chunk hC hSpec) (by rw [hc']; omega) (by omega) hpz'
  refine ⟨_, hStep, ?_⟩
  rw [← hs]; simp only [CS.erase, rangePairs_push, hc', hseg']

theorem phase_data (a : AS BR TD SS) (hc : a.cursor = 104) (hseg : a.segCount = 1) (hng : a.nonGuardCount = 0)
    (hdc : a.dataCount = 0) (hsec : a.allSections.size = 0) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) 1
      (if prog.scratch.isSome then 1 else 0) a (dataUpd prog bs L a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hD := L.hCmdPlacement.2.2.2.1
  have hS := L.hScratchSpec
  unfold DataCmdPlacement at hD
  unfold ScratchLayoutSpec at hS
  unfold dataUpd
  cases h1 : prog.scratch with
  | none =>
    cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;> simp only [h1, h2, h3] at hD hS ⊢ <;>
      first | exact (phase_zero _ _) | exact hS.elim | exact hD.elim
  | some sc =>
    cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;> simp only [h1, h2, h3] at hD hS ⊢ <;>
      try exact hS.elim
    rename_i scVm scAddr
    obtain ⟨hTx, cSeg, cSec, hSeg, hSec, hCSeg, hCSec⟩ := hD
    obtain ⟨hSz0, hSzMax, _, _, hVm0, hVmPg, hVmMax, hSzLe, hAddr⟩ := hS
    refine phase_one (fun s hs => ?_)
    have hc' : s.cursor = 104 := by rw [← hc, ← hs]; rfl
    have hseg' : s.segCount = 1 := by rw [← hseg, ← hs]; rfl
    have hng' : s.nonGuardCount = 0 := by rw [← hng, ← hs]; rfl
    have hdc' : s.dataCount = 0 := by rw [← hdc, ← hs]; rfl
    have hsec' : s.allSections.size = 0 := by rw [← hsec, ← hs]; rfl
    rw [hO.2.1, ← hc'] at hCSeg hCSec
    have hTx' := hO.2.2.1; rw [h1] at hTx'; simp at hTx'
    have hEndB := hO.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hKs := hO.2.2.2.2.2.2.2.2.2.2.2.1
    have hKc := hO.2.2.2.1
    have hSy := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨lbl1, lbl2, hStep⟩ := cmdBody_data mkBR mkTD mkSS bs L.headerEnd prog.target.profile 1 s cSeg cSec
      scAddr scVm sc.size hCSeg hCSec hSeg hSec (by omega) (by omega) (by omega) hdc' (by omega)
      (by rw [hAddr]; rfl) hVmPg hVmMax hVm0
      (by rw [hAddr]; unfold maxSegmentVmSize pageSize maxU64Nat at *; omega)
      hSz0 (by have : sc.size.toNat ≤ scVm.toNat := hSzLe; exact this)
    refine ⟨_, hStep, ?_⟩
    rw [← hs]; simp only [CS.erase, rangePairs_push, hc', bssSec]

theorem phase_text (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.textCmdOff)
    (hseg : a.segCount = 1 + (if prog.scratch.isSome then 1 else 0))
    (hng : a.nonGuardCount = (if prog.scratch.isSome then 1 else 0))
    (hdc : a.dataCount = (if prog.scratch.isSome then 1 else 0))
    (hsec : a.allSections.size = (if prog.scratch.isSome then 1 else 0))
    (htc : a.textCount = 0) (hts : a.textSection? = none) (hcs : a.constSection? = none) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci 1 a (textUpd prog bs L a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hB := hwxLayout_basic_bounds prog bs L
  have hTVm := L.hTextVm
  have hTFS := hTVm.2.2.1
  have hCVA := hTVm.2.2.2.2.2.1
  have hNG := L.hNonGuardVm
  have hTVmA := hTVm.1
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = L.textCmdOff := by rw [← hc, ← hs]; rfl
  have hseg' : s.segCount = 1 + (if prog.scratch.isSome then 1 else 0) := by rw [← hseg, ← hs]; rfl
  have hng' : s.nonGuardCount = (if prog.scratch.isSome then 1 else 0) := by rw [← hng, ← hs]; rfl
  have hdc' : s.dataCount = (if prog.scratch.isSome then 1 else 0) := by rw [← hdc, ← hs]; rfl
  have hsec' : s.allSections.size = (if prog.scratch.isSome then 1 else 0) := by rw [← hsec, ← hs]; rfl
  have htc' : s.textCount = 0 := by rw [← htc, ← hs]; rfl
  have hts' : s.textSection? = none := by rw [← hts, ← hs]; rfl
  have hcs' : s.constSection? = none := by rw [← hcs, ← hs]; rfl
  have hScB : (if prog.scratch.isSome then 1 else 0) ≤ 1 := by split <;> omega
  obtain ⟨cSeg, cSecT, cSecC, hSeg, hSecT, hSecC, hCSeg, hCSecT, hCSecC⟩ := L.hCmdPlacement.2.2.2.2.1
  rw [← hc'] at hCSeg hCSecT hCSecC
  have hTVmU64 : L.textVmSize.toUInt64.toNat = L.textVmSize :=
    u64_toNat_of_le _ (by unfold maxSegmentVmSize maxU64Nat at *; omega)
  have hTFOU64 : L.textFileOff.toUInt64.toNat = L.textFileOff :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hTFSU64 : L.textFileSize.toUInt64.toNat = L.textFileSize :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hEncU64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
    u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
  have hConstU64 : prog.constants.size.toUInt64.toNat = prog.constants.size :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hScVmLe : (Option.map UInt64.toNat L.scratchVmSize?).getD 0 ≤ maxTotalNonGuardVmSize := by omega
  have hSum : L.textVmAddr.toNat + L.textVmSize.toUInt64.toNat ≤ maxU64Nat := by
    rw [hTVmU64, hTVmA]; unfold maxTotalNonGuardVmSize pageSize maxU64Nat at *; omega
  have hConstAl : L.constRelOff % 64 = 0 := by rw [hTVm.2.1]; exact alignUp_dvd_local _ 64 (by omega)
  obtain ⟨lbl2, hStep1⟩ := sectBody_step bs cSeg cSecT s.cursor 0 (s.allSections.size + 1) "__TEXT" "__text" L.textVmAddr
    L.textVmSize.toUInt64 L.textVmAddr L.encText.bytes.size.toUInt64 L.textFileOff.toUInt32 4 L.reloff.toUInt32
    prog.relocations.size.toUInt32 (if prog.relocations.isEmpty then 0x28 else 0x128)
    s.allSections s.sectVmRanges #[] hCSeg (by simpa using hCSecT) ⟨_, _, _, _, _, hSeg⟩ hSecT (by decide)
    (by have : (1 <<< (4 : UInt32).toNat) = 16 := rfl
        rw [this]; have := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold pageSize at this; omega)
    (by intro h0; have h1 : L.encText.bytes.size.toUInt64.toNat = 0 := by rw [h0]; rfl
        rw [hEncU64] at h1; have := hB.2.2.2.2.2.2.2.2.2.2.2.1; omega) hSum
    ⟨Nat.le_refl _, by rw [hEncU64, hTVmU64]; omega⟩ rfl (by omega)
  obtain ⟨lbl3, hStep2⟩ := sectBody_step bs cSeg cSecC s.cursor 1 (s.allSections.size + 2) "__TEXT" "__const" L.textVmAddr
    L.textVmSize.toUInt64 L.constVmAddr prog.constants.size.toUInt64 (L.textFileOff + L.constRelOff).toUInt32 6 0 0 0x26
    (s.allSections.push (textSecOf prog bs L s.allSections.size))
    (s.sectVmRanges.push { label := lbl2, start := L.textVmAddr.toNat, size := L.encText.bytes.size.toUInt64.toNat })
    (#[].push (textSecOf prog bs L s.allSections.size)) hCSeg (by simpa using hCSecC) ⟨_, _, _, _, _, hSeg⟩ hSecC
    (by decide)
    (by have : (1 <<< (6 : UInt32).toNat) = 64 := rfl
        rw [this, hCVA]; have := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold pageSize at this; omega)
    (by intro h0; have h1 : prog.constants.size.toUInt64.toNat = 0 := by rw [h0]; rfl
        rw [hConstU64] at h1; have := L.hConstPos; omega)
    hSum ⟨by rw [hCVA]; omega, by rw [hConstU64, hTVmU64, hCVA]; omega⟩
    (by rw [Array.size_push]) (by omega)
  have hLoop := forIn_range_two _ _ _ _ hStep1 hStep2
  have hTxt := fun fr => textSecLoop_ok prog bs L fr
    (textSecOf prog bs L s.allSections.size) (constSecOf prog bs L s.allSections.size)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨lbl1, lbl4, hStep⟩ := cmdBody_text mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s
    L.textVmAddr L.textVmSize.toUInt64 L.textFileOff.toUInt64 L.textFileSize.toUInt64
    (if prog.scratch.isSome then 4 else 0) _ _ _ _ _
    (fun fr => if prog.relocations.isEmpty then fr
      else fr.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 })
    (segReads_of_chunk hCSeg hSeg) (by have := hO.2.2.2.1; omega) (by split at hseg' <;> omega)
    (by split at hng' <;> omega) htc' hts' hcs'
    (by intro h0; have h1 : L.textVmSize.toUInt64.toNat = 0 := by rw [h0]; rfl
        rw [hTVmU64] at h1; omega) hSum
    (hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hTVmU64]; exact hTVm.2.2.2.2.1) (by rw [hTFOU64]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by show (0 : UInt64).toNat < L.textFileSize.toUInt64.toNat; rw [hTFSU64, UInt64.toNat_zero]; omega)
    (by show L.textFileSize.toUInt64.toNat ≤ L.textVmSize.toUInt64.toNat; rw [hTFSU64, hTVmU64]; omega)
    (by rw [hTFOU64, hTFSU64]; unfold maxFileSize maxU64Nat at *; omega)
    (by split <;> simp)
    (by intro h4; split at hdc'
        · omega
        · rename_i hns; simp [hns] at h4)
    hLoop hTxt
  refine ⟨_, hStep, ?_⟩
  rw [← hs]
  simp only [CS.erase, rangePairs_push, hc', textUpd, relocRanges, hTVmU64, hTFOU64, hTFSU64, hEncU64, hConstU64]
  split <;> simp only [rangePairs_push, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> rfl

theorem phase_kern (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.kernCmdOff)
    (hseg : a.segCount = 2 + (if prog.scratch.isSome then 1 else 0))
    (hng : a.nonGuardCount = 1 + (if prog.scratch.isSome then 1 else 0))
    (hsec : a.allSections.size = 2 + (if prog.scratch.isSome then 1 else 0))
    (hkc : a.kernCount = 0) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci
      (if prog.kernel.isSome then 1 else 0) a (kernUpd prog bs L a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hB := hwxLayout_basic_bounds prog bs L
  have hTVm := L.hTextVm
  have hNG := L.hNonGuardVm
  have hTVmA := hTVm.1
  have hKP := L.hCmdPlacement.2.2.2.2.2.2.1
  have hKS := L.hKernSpec
  have hOff := L.hOffsets
  have hPay := L.hPayloads.2.2.1
  unfold KernCmdPlacement at hKP
  unfold KernLayoutSpec at hKS
  unfold kernUpd
  have hScB : (if prog.scratch.isSome then 1 else 0) ≤ 1 := by split <;> omega
  cases h1 : prog.kernel with
  | none =>
    cases h2 : L.kernVmAddr? <;> simp only [h1, h2] at hKP ⊢ <;>
      first | exact (phase_zero _ _) | exact hKP.elim
  | some kb =>
    cases h2 : L.kernVmAddr? <;> simp only [h1, h2] at hKP hKS ⊢ <;> try exact hKP.elim
    rename_i kAddr
    cases h3 : L.kernOrdinal? <;> simp only [h3] at hKS <;> try exact hKS.elim
    obtain ⟨⟨cSeg, cSec, hSeg, hSec, hCSeg, hCSec⟩, _, _⟩ := hKP
    obtain ⟨hKb0, hKbMax, hKVm, hKVmMax, hKA, _⟩ := hKS
    have hKFO : L.kernFileOff = alignUp (L.textFileOff + L.textFileSize) pageSize := by
      have h := hOff.2.2.2.2.1; rw [h1] at h; exact h
    have hKC := hPay kb h1
    have hKFOle : L.kernFileOff + kb.size ≤ bs.size := hKC.1
    have hKFOpg : L.kernFileOff % pageSize = 0 := by rw [hKFO]; exact alignUp_dvd_local _ _ (by unfold pageSize; omega)
    have hKVmGe : kb.size ≤ L.kernVmSize := by rw [hKVm]; exact alignUp_ge_local _ _
    have hKVmPg : L.kernVmSize % pageSize = 0 := by rw [hKVm]; exact alignUp_dvd_local _ _ (by unfold pageSize; omega)
    have hTVmPg := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTVaPg := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hKAPg : kAddr.toNat % pageSize = 0 := by rw [hKA]; unfold pageSize at hTVmPg hTVaPg ⊢; omega
    have hKVmU64 : L.kernVmSize.toUInt64.toNat = L.kernVmSize :=
      u64_toNat_of_le _ (by unfold maxSegmentVmSize maxU64Nat at *; omega)
    have hKFOU64 : L.kernFileOff.toUInt64.toNat = L.kernFileOff :=
      u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
    have hKFOU32 : L.kernFileOff.toUInt32.toNat = L.kernFileOff :=
      u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
    have hKbU64 : kb.size.toUInt64.toNat = kb.size :=
      u64_toNat_of_le _ (by unfold maxSegmentVmSize maxU64Nat at *; omega)
    have hScVmLe : (Option.map UInt64.toNat L.scratchVmSize?).getD 0 ≤ maxTotalNonGuardVmSize := by omega
    have hSum : kAddr.toNat + L.kernVmSize.toUInt64.toNat ≤ maxU64Nat := by
      rw [hKVmU64, hKA, hTVmA]; unfold maxTotalNonGuardVmSize pageSize maxU64Nat at *; omega
    refine phase_one (fun s hs => ?_)
    have hc' : s.cursor = L.kernCmdOff := by rw [← hc, ← hs]; rfl
    have hseg' : s.segCount = 2 + (if prog.scratch.isSome then 1 else 0) := by rw [← hseg, ← hs]; rfl
    have hng' : s.nonGuardCount = 1 + (if prog.scratch.isSome then 1 else 0) := by rw [← hng, ← hs]; rfl
    have hsec' : s.allSections.size = 2 + (if prog.scratch.isSome then 1 else 0) := by rw [← hsec, ← hs]; rfl
    have hkc' : s.kernCount = 0 := by rw [← hkc, ← hs]; rfl
    rw [← hc'] at hCSeg hCSec
    obtain ⟨lblS, hStepS⟩ := sectBody_step bs cSeg cSec s.cursor 0 (s.allSections.size + 1) "__KERN_0" "__kern_0"
      kAddr L.kernVmSize.toUInt64 kAddr kb.size.toUInt64 L.kernFileOff.toUInt32 6 0 0 0x26
      s.allSections s.sectVmRanges #[] hCSeg (by simpa using hCSec) ⟨_, _, _, _, _, hSeg⟩ hSec (by decide)
      (by have : (1 <<< (6 : UInt32).toNat) = 64 := rfl
          rw [this]; unfold pageSize at hKAPg; omega)
      (by intro h0; have h1 : kb.size.toUInt64.toNat = 0 := by rw [h0]; rfl
          rw [hKbU64] at h1; omega) hSum
      ⟨Nat.le_refl _, by rw [hKbU64, hKVmU64]; omega⟩ rfl (by omega)
    have hLoop := forIn_range_one _ _ _ hStepS
    obtain ⟨lbl1, lbl4, hStep⟩ := cmdBody_kern mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s
      kAddr L.kernVmSize.toUInt64 L.kernFileOff.toUInt64 kb.size.toUInt64 (kernSecOf prog bs L s.allSections.size kAddr kb)
      _ _ _ (segReads_of_chunk hCSeg hSeg)
      (by have hSy := hO.2.2.2.2.1; rw [h1] at hSy; simp only [Option.isSome_some, ↓reduceIte] at hSy
          have := hO.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hO.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
      (by split at hseg' <;> omega) (by split at hng' <;> omega) hkc'
      (by intro h0; have h1 : L.kernVmSize.toUInt64.toNat = 0 := by rw [h0]; rfl
          rw [hKVmU64] at h1; omega) hSum hKAPg (by rw [hKVmU64]; exact hKVmMax)
      (by rw [hKFOU64]; exact hKFOpg)
      (by show (0 : UInt64).toNat < kb.size.toUInt64.toNat; rw [hKbU64, UInt64.toNat_zero]; omega)
      (by show kb.size.toUInt64.toNat ≤ L.kernVmSize.toUInt64.toNat; rw [hKbU64, hKVmU64]; omega)
      (by rw [hKFOU64, hKbU64]; unfold maxFileSize maxU64Nat at *; omega)
      hLoop (by simp [kernSecOf]) rfl rfl
      (by show kAddr.toNat % 64 = 0; unfold pageSize at hKAPg; omega)
      (by show kb.size.toUInt64.toNat ≤ maxSegmentVmSize; rw [hKbU64]; exact hKbMax) rfl rfl
      (by show L.kernFileOff.toUInt32.toNat % (1 <<< (6 : UInt32).toNat) = 0
          rw [hKFOU32]; have : (1 <<< (6 : UInt32).toNat) = 64 := rfl
          rw [this]; unfold pageSize at hKFOpg; omega)
      (by show L.kernFileOff.toUInt64.toNat ≤ L.kernFileOff.toUInt32.toUInt64.toNat
          rw [UInt32.toNat_toUInt64, hKFOU32, hKFOU64]; omega)
      (by show L.kernFileOff.toUInt32.toNat - L.kernFileOff.toUInt64.toNat = kAddr.toNat - kAddr.toNat
          rw [hKFOU32, hKFOU64]; omega)
      (by show L.kernFileOff.toUInt32.toNat + kb.size.toUInt64.toNat ≤ L.kernFileOff.toUInt64.toNat + kb.size.toUInt64.toNat
          rw [hKFOU32, hKFOU64]; omega)
    refine ⟨_, hStep, ?_⟩
    rw [← hs]
    simp only [CS.erase, rangePairs_push, hc', hKVmU64, hKFOU64, hKbU64]
    rfl

theorem phase_fvm (ci : Nat) (a : AS BR TD SS)
    (hc : a.cursor = L.kernCmdOff + (if prog.kernel.isSome then 152 else 0))
    (hseg : a.segCount = 2 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0))
    (hng : a.nonGuardCount = 1 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0))
    (hsec : a.allSections.size = 2 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0)) :
    ∀ j, j ≤ prog.surfaces.size →
      Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci j a (fvmAll mkSS prog bs L j a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hKP := L.hCmdPlacement.2.2.2.2.2.2.1
  have hSurfOffs : ∀ i, i < prog.surfaces.size →
      L.surfCmdOffs[i]! = L.kernCmdOff + (if prog.kernel.isSome then 152 else 0) + 152 * i := by
    intro i hi
    unfold KernCmdPlacement at hKP
    cases h1 : prog.kernel <;> cases h2 : L.kernVmAddr? <;> simp only [h1, h2] at hKP <;>
      first | exact hKP.elim | skip
    · simpa using hKP.2 i hi
    · simpa using hKP.2.2 i hi
  have hScB : (if prog.scratch.isSome then 1 else 0) ≤ 1 := by split <;> omega
  have hKB : (if prog.kernel.isSome then 1 else 0) ≤ 1 := by split <;> omega
  have hKB' : (if prog.kernel.isSome then 152 else 0) = 152 * (if prog.kernel.isSome then 1 else 0) := by
    split <;> rfl
  intro j
  induction j with
  | zero => intro _; exact phase_zero _ _
  | succ j ih =>
    intro hj
    refine phase_comp (ih (by omega)) (phase_one (fun s hs => ?_))
    obtain ⟨hbc, hbs, hbn, hba⟩ := fvmAll_basic mkSS prog bs L j a
    have hc' : s.cursor = L.surfCmdOffs[j]! := by
      rw [hSurfOffs j (by omega), ← hc, ← hbc, ← hs]; rfl
    have hseg' : s.segCount = a.segCount + j := by rw [← hbs, ← hs]; rfl
    have hng' : s.nonGuardCount = a.nonGuardCount + j := by rw [← hbn, ← hs]; rfl
    have hsec' : s.allSections.size = a.allSections.size + j := by rw [← hba, ← hs]; rfl
    have hSB := hwxLayout_surf_bounds prog bs L j (by omega)
    obtain ⟨_, _, hSecLeAl, hAl0, hAlPg, hAlMax, hAddrPg, hEndB, hOrdEq, hOrdLe, _⟩ := hSB
    have hSpanSec := (L.hSurfValid j (by omega)).2.2.2.2.2.2.2.2.2.1
    have hSpanNe := (L.hSurfValid j (by omega)).2.2.2.2.2.2.2.2.1
    have hPl := L.hCmdPlacement.2.2.2.2.2.2.2.1 j (by omega)
    have hAddrSum : L.surfVmAddrs[j]!.toNat + L.allocSizes[j]!.toNat ≤ maxU64Nat := by
      unfold pageSize maxTotalNonGuardVmSize maxU64Nat at *; omega
    have hSecNe : L.sectSizes[j]! ≠ 0 := by
      intro h0; have h1 : L.sectSizes[j]!.toNat = 0 := by rw [h0]; rfl
      have : L.spans[j]!.toNat ≤ L.sectSizes[j]!.toNat := hSpanSec
      have h2 : L.spans[j]!.toNat ≠ 0 := fun h => hSpanNe (UInt64.toNat_inj.mp (by simpa using h))
      omega
    have hTot : L.surfOrdinals[j]! = 3 + (if prog.scratch.isSome then 1 else 0) +
        (if prog.kernel.isSome then 1 else 0) + j := by
      rw [hOrdEq]; split <;> omega
    have hSyE := hO.2.2.2.2.1
    have hSyB := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPdB := hO.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hKc := hO.2.2.2.1
    have hSO := hSurfOffs j (by omega)
    simp only at hPl
    cases hd : prog.surfaces[j]!.direction with
    | input =>
      rw [hd] at hPl
      simp only at hPl
      obtain ⟨cSeg, cSec, hSeg, hSec, hCSeg, hCSec⟩ := hPl
      rw [← hc'] at hCSeg hCSec
      obtain ⟨lblS, hStepS⟩ := sectBody_step bs cSeg cSec s.cursor 0 (s.allSections.size + 1) "__FVMLIB" "__const"
        L.surfVmAddrs[j]! L.allocSizes[j]! L.surfVmAddrs[j]! L.sectSizes[j]! 0 14 0 0 0x21
        s.allSections s.sectVmRanges #[] hCSeg (by simpa using hCSec) ⟨_, _, _, _, _, hSeg⟩ hSec (by decide)
        (by have : (1 <<< (14 : UInt32).toNat) = pageSize := rfl
            rw [this]; exact hAddrPg) hSecNe hAddrSum ⟨Nat.le_refl _, by omega⟩ rfl (by omega)
      have hLoop := forIn_range_one _ _ _ hStepS
      obtain ⟨lbl1, hStep⟩ := cmdBody_fvmlib mkBR mkTD mkSS bs L.headerEnd prog.target.profile (ci + j) s
        L.surfVmAddrs[j]! L.allocSizes[j]! .input (surfSecOf prog bs L s.allSections.size j) _ _ _
        (segReads_of_chunk hCSeg hSeg) (by omega) (by omega) (by omega)
        (by intro h0; have h1 : L.allocSizes[j]!.toNat = 0 := by rw [h0]; rfl
            omega) hAddrSum hAddrPg hAlPg hAlMax hLoop (by simp [surfSecOf, hd, fvmSectName, fvmSectFlags])
        rfl rfl rfl rfl (by simp [surfSecOf, hd, fvmSectName]) (by simp [surfSecOf, hd, fvmSectFlags])
      refine ⟨_, hStep, ?_⟩
      rw [show fvmAll mkSS prog bs L (j + 1) a = fvmUpd mkSS prog bs L j (fvmAll mkSS prog bs L j a) from rfl, ← hs]
      simp only [fvmUpd, CS.erase, rangePairs_push, surfSecOf, hd, fvmSectName, fvmSectFlags]
    | output =>
      rw [hd] at hPl
      simp only at hPl
      obtain ⟨cSeg, cSec, hSeg, hSec, hCSeg, hCSec⟩ := hPl
      rw [← hc'] at hCSeg hCSec
      obtain ⟨lblS, hStepS⟩ := sectBody_step bs cSeg cSec s.cursor 0 (s.allSections.size + 1) "__FVMLIB" "__data"
        L.surfVmAddrs[j]! L.allocSizes[j]! L.surfVmAddrs[j]! L.sectSizes[j]! 0 14 0 0 0x23
        s.allSections s.sectVmRanges #[] hCSeg (by simpa using hCSec) ⟨_, _, _, _, _, hSeg⟩ hSec (by decide)
        (by have : (1 <<< (14 : UInt32).toNat) = pageSize := rfl
            rw [this]; exact hAddrPg) hSecNe hAddrSum ⟨Nat.le_refl _, by omega⟩ rfl (by omega)
      have hLoop := forIn_range_one _ _ _ hStepS
      obtain ⟨lbl1, hStep⟩ := cmdBody_fvmlib mkBR mkTD mkSS bs L.headerEnd prog.target.profile (ci + j) s
        L.surfVmAddrs[j]! L.allocSizes[j]! .output (surfSecOf prog bs L s.allSections.size j) _ _ _
        (segReads_of_chunk hCSeg hSeg) (by omega) (by omega) (by omega)
        (by intro h0; have h1 : L.allocSizes[j]!.toNat = 0 := by rw [h0]; rfl
            omega) hAddrSum hAddrPg hAlPg hAlMax hLoop (by simp [surfSecOf, hd, fvmSectName, fvmSectFlags])
        rfl rfl rfl rfl (by simp [surfSecOf, hd, fvmSectName]) (by simp [surfSecOf, hd, fvmSectFlags])
      refine ⟨_, hStep, ?_⟩
      rw [show fvmAll mkSS prog bs L (j + 1) a = fvmUpd mkSS prog bs L j (fvmAll mkSS prog bs L j a) from rfl, ← hs]
      simp only [fvmUpd, CS.erase, rangePairs_push, surfSecOf, hd, fvmSectName, fvmSectFlags]


theorem phase_sym (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.symtabCmdOff) (hst : a.symtab? = none) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci 1 a (symUpd prog bs L a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hP := L.hCmdPlacement.2.2.2.2.2.2.2.2.2
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = L.symtabCmdOff := by rw [← hc, ← hs]; rfl
  have hst' : s.symtab? = none := by rw [← hst, ← hs]; rfl
  have hStep := cmdBody_symtab mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s
    L.symoff.toUInt32 prog.surfaces.size.toUInt32 L.stroff.toUInt32 L.strtab.size.toUInt32
    (by rw [hc']; exact hP.1) (by rw [hc']; exact hP.2.1) (by rw [hc']; exact hP.2.2.1) (by rw [hc']; exact hP.2.2.2.1)
    (by rw [hc']; exact hP.2.2.2.2.1) (by rw [hc']; exact hP.2.2.2.2.2.1)
    (by have := hO.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hO.2.2.2.2.2.2.2.2.2.2.2.2.2; omega) hst'
  refine ⟨_, hStep, ?_⟩
  rw [← hs]; simp only [CS.erase, symUpd, hc']

theorem phase_br (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.symtabCmdOff + 24) :
    ∀ j, j ≤ prog.surfaces.size →
      Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci j a (brAll mkBR prog bs L j a) := by
  intro j
  induction j with
  | zero => intro _; exact phase_zero _ _
  | succ j ih =>
    intro hj
    refine phase_comp (ih (by omega)) (phase_one (fun s hs => ?_))
    have hbc := brAll_cursor mkBR prog bs L j a
    have hOffEq := (L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)).1
    have hc' : s.cursor = L.bufRefOffs[j]! := by rw [hOffEq, ← hc, ← hbc, ← hs]; rfl
    obtain ⟨hEnd, r0, r4, r8, r16, rN, hN1, hN2⟩ := hwxLayout_bufRef_reads prog bs L j (by omega)
    rw [← hc'] at hEnd r0 r4 r8 r16 rN
    have hStep := cmdBody_bufRef mkBR mkTD mkSS bs L.headerEnd prog.target.profile (ci + j) s _ _
      r0 r4 r8 r16 rN hN1 hN2 hEnd
    refine ⟨_, hStep, ?_⟩
    simp only [brAll]; rw [← hs]; simp only [CS.erase]

theorem phase_td (ci : Nat) (a : AS BR TD SS)
    (hc : a.cursor = L.symtabCmdOff + 24 + 32 * prog.surfaces.size) :
    ∀ j, j ≤ prog.surfaces.size →
      Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci j a (tdAll mkTD prog bs L j a) := by
  intro j
  induction j with
  | zero => intro _; exact phase_zero _ _
  | succ j ih =>
    intro hj
    refine phase_comp (ih (by omega)) (phase_one (fun s hs => ?_))
    have hbc := tdAll_cursor mkTD prog bs L j a
    have hOffEq := (L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)).1
    have hc' : s.cursor = L.tensorDescOffs[j]! := by
      rw [hOffEq, show s.cursor = (tdAll mkTD prog bs L j a).cursor by rw [← hs]; rfl, hbc, hc]; rfl
    obtain ⟨hcs1, hcs2, hcs3, hcsU, hEnd, r0, r4, r8, r14, r28, r2c, r30, r34, r50, r58, r60, r7c, hsoU,
      hSym1, hSym2, hSh1, hSh2, rSym, rShort, hBuild, hSlice⟩ := hwxLayout_tensorDesc_reads prog bs L j (by omega)
    rw [← hc'] at hEnd r0 r4 r8 r14 r28 r2c r30 r34 r50 r58 r60 r7c rSym rShort hSlice
    rw [← hsoU] at rShort
    have hStep := cmdBody_tensor mkBR mkTD mkSS bs L.headerEnd prog.target.profile (ci + j) s _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ r0 r4 hcsU hcs1 hcs2 hcs3 hEnd r8 r14 r28 r2c r30 r34 r50 r58 r60 r7c rSym hSym1 hSym2
      hsoU.symm rShort hSh1 hSh2 hBuild hSlice
    refine ⟨_, hStep, ?_⟩
    simp only [tdAll]; rw [← hs]; simp only [CS.erase]

theorem phase_pd (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.progDescOff) (hpd : a.progDescLoc? = none) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci 1 a (pdUpd prog bs L a) := by
  obtain ⟨hSz, hSzU, hEnd, r0, r4, r8⟩ := hwxLayout_progDesc_reads prog bs L
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = L.progDescOff := by rw [← hc, ← hs]; rfl
  have hpd' : s.progDescLoc? = none := by rw [← hpd, ← hs]; rfl
  rw [← hc'] at hEnd r0 r4 r8
  have hStep := cmdBody_progDesc mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s _ _ r0 r4 hSzU
    (by rw [hSz]; split <;> simp) hEnd r8 hpd'
  refine ⟨_, hStep, ?_⟩
  rw [← hs]; simp only [CS.erase, pdUpd, hc']

theorem phase_ident (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.identOff) (hid : a.ident? = none) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci
      (if prog.ident.isSome then 1 else 0) a (identUpd prog bs L a) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hPost := L.hIdentCmd
  have hPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold OptCmdPost at hPost
  unfold OptChunkOffSpec at hPl
  unfold identUpd
  cases h1 : prog.ident <;> cases h2 : L.identCmd? <;> simp only [h1, h2] at hPost hPl ⊢ <;>
    first | exact (phase_zero _ _) | exact hPost.elim | skip
  rename_i id c
  obtain ⟨hS1, hS2, hS3, r0, r4, rI⟩ := identCmdSpec_ok id c hPost
  obtain ⟨hNo, hC⟩ := hPl
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = L.identOff := by rw [← hc, ← hs]; rfl
  have hid' : s.ident? = none := by rw [← hid, ← hs]; rfl
  rw [← hc'] at hC
  have hStep := cmdBody_ident mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s c.size.toUInt32 c.size id
    (by simpa using (chunkAt_readU32LE hC (p := 0) (by omega)).trans r0)
    ((chunkAt_readU32LE hC (p := 4) (by omega)).trans r4)
    (u32_toNat_of_le _ (by unfold maxU32Nat; omega)) hS1 hS2 hS3 (by have := hO.2.2.2.2.2.2.2.2.1; omega)
    (fun lbl => chunkAt_readFixedAscii hC (p := 8) (width := c.size - 8) (by omega) (rI lbl)) hid'
  refine ⟨_, hStep, ?_⟩
  rw [← hs]; simp only [CS.erase, hc']

theorem phase_note (ci : Nat) (a : AS BR TD SS) (hc : a.cursor = L.noteOff) (hnv : a.noteVer? = none) :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) ci
      (if prog.noteVersion.isSome then 1 else 0) a (noteUpd prog bs L a) := by
  have hPost := L.hNoteCmd
  have hPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAllow := L.hNoteAllow
  unfold OptCmdPost at hPost
  unfold OptChunkOffSpec at hPl
  unfold noteUpd
  cases h1 : prog.noteVersion <;> cases h2 : L.noteCmd? <;> simp only [h1, h2] at hPost hPl hAllow ⊢ <;>
    first | exact (phase_zero _ _) | exact hPost.elim | skip
  rename_i v c
  obtain ⟨hS, r0, r4, rN, r24, r32, r40, r44⟩ := noteCmdSpec_ok v c hPost
  obtain ⟨hEnd, hC⟩ := hPl
  refine phase_one (fun s hs => ?_)
  have hc' : s.cursor = L.noteOff := by rw [← hc, ← hs]; rfl
  have hnv' : s.noteVer? = none := by rw [← hnv, ← hs]; rfl
  rw [← hc'] at hC
  have hStep := cmdBody_note mkBR mkTD mkSS bs L.headerEnd prog.target.profile ci s v
    (by simpa using (chunkAt_readU32LE hC (p := 0) (by omega)).trans r0)
    ((chunkAt_readU32LE hC (p := 4) (by omega)).trans r4)
    (fun lbl => chunkAt_readFixedAscii hC (p := 8) (width := 16) (by omega) (rN lbl))
    ((chunkAt_readU64LE hC (p := 24) (by omega)).trans r24)
    ((chunkAt_readU64LE hC (p := 32) (by omega)).trans r32)
    ((chunkAt_readU32LE hC (p := 40) (by omega)).trans r40)
    ((chunkAt_readU32LE hC (p := 44) (by omega)).trans r44)
    (by omega) (hAllow rfl) hnv'
  refine ⟨_, hStep, ?_⟩
  rw [← hs]; simp only [CS.erase, hc']

theorem cmdLoop_phase :
    Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) 0 L.ncmds
      (cs0 BR TD SS).erase (asFinal mkBR mkTD mkSS prog bs L) := by
  have hO := hwxLayout_cmd_offsets prog bs L
  have hOff := L.hOffsets
  have hScB : (if prog.scratch.isSome then 1 else 0) ≤ 1 := by split <;> omega
  -- the intermediate abstract states
  let a1 : AS BR TD SS := pzUpd (cs0 BR TD SS).erase
  let a2 := dataUpd prog bs L a1
  let a3 := textUpd prog bs L a2
  let a4 := kernUpd prog bs L a3
  let a5 := fvmAll mkSS prog bs L prog.surfaces.size a4
  let a6 := symUpd prog bs L a5
  let a7 := brAll mkBR prog bs L prog.surfaces.size a6
  let a8 := tdAll mkTD prog bs L prog.surfaces.size a7
  let a9 := pdUpd prog bs L a8
  let a10 := identUpd prog bs L a9
  have h2 : a2.cursor = L.textCmdOff ∧ a2.segCount = 1 + (if prog.scratch.isSome then 1 else 0) ∧
      a2.nonGuardCount = (if prog.scratch.isSome then 1 else 0) ∧
      a2.dataCount = (if prog.scratch.isSome then 1 else 0) ∧
      a2.allSections.size = (if prog.scratch.isSome then 1 else 0) ∧
      a2.textCount = 0 ∧ a2.textSection? = none ∧ a2.constSection? = none ∧ a2.kernCount = 0 ∧
      a2.symtab? = none ∧ a2.progDescLoc? = none ∧ a2.ident? = none ∧ a2.noteVer? = none := by
    have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
    have hT := hO.2.2.1
    simp only [a2, a1, dataUpd, pzUpd]
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;>
      simp [h1, h2, h3, cs0, CS.erase] at hS hT ⊢ <;> omega
  have h3 : a3.cursor = L.kernCmdOff ∧ a3.segCount = 2 + (if prog.scratch.isSome then 1 else 0) ∧
      a3.nonGuardCount = 1 + (if prog.scratch.isSome then 1 else 0) ∧
      a3.allSections.size = 2 + (if prog.scratch.isSome then 1 else 0) ∧ a3.kernCount = 0 ∧
      a3.symtab? = none ∧ a3.progDescLoc? = none ∧ a3.ident? = none ∧ a3.noteVer? = none := by
    simp only [a3, textUpd, Array.size_push]
    refine ⟨by rw [h2.1, hO.2.2.2.1], by rw [h2.2.1]; omega, by rw [h2.2.2.1]; omega, by rw [h2.2.2.2.2.1]; omega,
      h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have h4 : a4.cursor = L.kernCmdOff + (if prog.kernel.isSome then 152 else 0) ∧
      a4.segCount = 2 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0) ∧
      a4.nonGuardCount = 1 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0) ∧
      a4.allSections.size = 2 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0) ∧
      a4.symtab? = none ∧ a4.progDescLoc? = none ∧ a4.ident? = none ∧ a4.noteVer? = none := by
    obtain ⟨c3, s3, n3, l3, _, y3, p3, i3, v3⟩ := h3
    have hKS := L.hKernSpec; unfold KernLayoutSpec at hKS
    simp only [a4, kernUpd]
    cases h1 : prog.kernel <;> cases h2 : L.kernVmAddr? <;> cases h3 : L.kernOrdinal? <;>
      simp [h1, h2, h3, c3, s3, n3, l3, y3, p3, i3, v3] at hKS ⊢ <;> omega
  have h5 : a5.cursor = L.symtabCmdOff ∧ a5.symtab? = none ∧ a5.progDescLoc? = none ∧ a5.ident? = none ∧
      a5.noteVer? = none := by
    obtain ⟨hc5, _, _, _⟩ := fvmAll_basic mkSS prog bs L prog.surfaces.size a4
    obtain ⟨k1, k2, k3, k4⟩ := fvmAll_keep mkSS prog bs L prog.surfaces.size a4
    refine ⟨by rw [hc5, h4.1, hO.2.2.2.2.1], by rw [k1, h4.2.2.2.2.1], by rw [k2, h4.2.2.2.2.2.1],
      by rw [k3, h4.2.2.2.2.2.2.1], by rw [k4, h4.2.2.2.2.2.2.2]⟩
  have h6 : a6.cursor = L.symtabCmdOff + 24 ∧ a6.progDescLoc? = none ∧ a6.ident? = none ∧ a6.noteVer? = none :=
    ⟨by simp only [a6, symUpd, h5.1], h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
  have h7 : a7.cursor = L.symtabCmdOff + 24 + 32 * prog.surfaces.size ∧ a7.progDescLoc? = none ∧
      a7.ident? = none ∧ a7.noteVer? = none := by
    obtain ⟨k1, k2, k3⟩ := brAll_keep mkBR prog bs L prog.surfaces.size a6
    exact ⟨by rw [brAll_cursor, h6.1], by rw [k1, h6.2.1], by rw [k2, h6.2.2.1], by rw [k3, h6.2.2.2]⟩
  have h8 : a8.cursor = L.progDescOff ∧ a8.progDescLoc? = none ∧ a8.ident? = none ∧ a8.noteVer? = none := by
    obtain ⟨k1, k2, k3⟩ := tdAll_keep mkTD prog bs L prog.surfaces.size a7
    exact ⟨by rw [tdAll_cursor, h7.1, hO.2.2.2.2.2.1]; rfl, by rw [k1, h7.2.1], by rw [k2, h7.2.2.1],
      by rw [k3, h7.2.2.2]⟩
  have h9 : a9.cursor = L.identOff ∧ a9.ident? = none ∧ a9.noteVer? = none :=
    ⟨by simp only [a9, pdUpd, h8.1, hO.2.2.2.2.2.2.1], h8.2.2.1, h8.2.2.2⟩
  have h10 : a10.cursor = L.noteOff ∧ a10.noteVer? = none := by
    have hPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPost := L.hIdentCmd
    unfold OptChunkOffSpec at hPl
    unfold OptCmdPost at hPost
    simp only [a10, identUpd]
    cases h1 : prog.ident <;> cases h2 : L.identCmd? <;> simp [h1, h2] at hPl hPost ⊢ <;>
      first | exact hPost.elim | (rw [h9.1, hPl]; exact ⟨trivial, h9.2.2⟩) | skip
    · exact ⟨by rw [h9.1, hPl], h9.2.2⟩
    · exact ⟨by rw [h9.1, hPl.1], h9.2.2⟩
  have hLen : L.ncmds = 1 + (if prog.scratch.isSome then 1 else 0) + 1 + (if prog.kernel.isSome then 1 else 0) +
      prog.surfaces.size + 1 + prog.surfaces.size + prog.surfaces.size + 1 +
      (if prog.ident.isSome then 1 else 0) + (if prog.noteVersion.isSome then 1 else 0) := by
    rw [hOff.1]; omega
  rw [hLen]
  have P1 : Phase (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) 0 1 (cs0 BR TD SS).erase a1 :=
    phase_pz mkBR mkTD mkSS prog bs L _ rfl rfl rfl
  have P2 := phase_comp P1 (phase_data mkBR mkTD mkSS prog bs L a1 rfl rfl rfl rfl rfl)
  obtain ⟨c2, s2, n2, d2, l2, tc2, ts2, cs2, _⟩ := h2
  have P3 := phase_comp P2 (phase_text mkBR mkTD mkSS prog bs L _ a2 c2 s2 n2 d2 l2 tc2 ts2 cs2)
  obtain ⟨c3, s3, n3, l3, kc3, _⟩ := h3
  have P4 := phase_comp P3 (phase_kern mkBR mkTD mkSS prog bs L _ a3 c3 s3 n3 l3 kc3)
  obtain ⟨c4, s4, n4, l4, _⟩ := h4
  have P5 := phase_comp P4 (phase_fvm mkBR mkTD mkSS prog bs L _ a4 c4 s4 n4 l4 _ (Nat.le_refl _))
  have P6 := phase_comp P5 (phase_sym mkBR mkTD mkSS prog bs L _ a5 h5.1 h5.2.1)
  have P7 := phase_comp P6 (phase_br mkBR mkTD mkSS prog bs L _ a6 h6.1 _ (Nat.le_refl _))
  have P8 := phase_comp P7 (phase_td mkBR mkTD mkSS prog bs L _ a7 h7.1 _ (Nat.le_refl _))
  have P9 := phase_comp P8 (phase_pd mkBR mkTD mkSS prog bs L _ a8 h8.1 h8.2.1)
  have P10 := phase_comp P9 (phase_ident mkBR mkTD mkSS prog bs L _ a9 h9.1 h9.2.1)
  exact phase_comp P10 (phase_note mkBR mkTD mkSS prog bs L _ a10 h10.1 h10.2)

/-- The main load-command loop of `validateHwx` (generic copy) succeeds on an `emitHwx` container. -/
theorem cmdLoop_ok :
    ∃ sF : CS BR TD SS,
      forIn (m := Except String) [:L.ncmds.toUInt32.toNat] (cs0 BR TD SS).tup
        (cmdBodyG mkBR mkTD mkSS bs L.headerEnd prog.target.profile) = .ok sF.tup ∧
      sF.erase = asFinal mkBR mkTD mkSS prog bs L := by
  have hB := hwxLayout_basic_bounds prog bs L
  obtain ⟨sF, hY, he⟩ := cmdLoop_phase mkBR mkTD mkSS prog bs L (cs0 BR TD SS) rfl
  refine ⟨sF, ?_, he⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, hB.2.2.2.2.2.2.2.2.2.1]
  exact forInRangeYields_to_forIn hY

end Chain

end Vane.Proofs.C5HwxRoundTrip
