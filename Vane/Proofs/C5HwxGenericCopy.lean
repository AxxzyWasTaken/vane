import Vane.Proofs.C5HwxValidateHelpers

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

section Generic
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (mkBR : UInt64 → String → BR) (brAddr : BR → UInt64) (brShort : BR → String)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS) (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)

/-- Body of the per-segment section loop of `validateHwx`. -/
def sectBodyG (bs : ByteArray) (cursor : Nat) (segName : String) (vmaddr vmsize : UInt64) (si : Nat)
    (__s : Array SectionInfo × Array ByteRange × Array SectionInfo) :
    Except String (ForInStep (Array SectionInfo × Array ByteRange × Array SectionInfo)) := do
  let mut allSections := __s.fst
  let __s := __s.snd
  let mut sectVmRanges := __s.fst
  let mut segSects := __s.snd
  let sOff := cursor + 72 + si * 80
  let sectName ← readFixedAscii bs sOff 16 s!"section name in '{segName}'"
  -- Check segname matches parent segment's segname byte-for-byte
  let parentSegRaw ← readSlice bs (cursor + 8) 16
  let sectSegRaw ← readSlice bs (sOff + 16) 16
  checkBytesEqual sectSegRaw parentSegRaw s!"section '{sectName}' segname vs parent '{segName}'"
  let addr ← readU64LE bs (sOff + 0x20)
  let size ← readU64LE bs (sOff + 0x28)
  let offset ← readU32LE bs (sOff + 0x30)
  let align ← readU32LE bs (sOff + 0x34)
  let reloff ← readU32LE bs (sOff + 0x38)
  let nreloc ← readU32LE bs (sOff + 0x3c)
  let sFlags ← readU32LE bs (sOff + 0x40)
  checkAllZero bs (sOff + 0x44) 12 s!"section '{segName},{sectName}' reserved bytes"

  if align > 31 then
    throw s!"section '{segName},{sectName}': align {align} > 31"
  let alignBytes := 1 <<< align.toNat
  if addr.toNat % alignBytes != 0 then
    throw s!"section '{segName},{sectName}': addr {toHex addr.toNat} not aligned to 2^{align}"
  if size == 0 then
    throw s!"section '{segName},{sectName}': size must be > 0"
  let sectEnd ← addU64 addr size s!"section '{segName},{sectName}' end"
  let segEnd ← addU64 vmaddr vmsize s!"segment '{segName}' end"
  if addr < vmaddr || sectEnd > segEnd then
    throw s!"section '{segName},{sectName}' [{toHex addr.toNat}, {toHex sectEnd.toNat}) outside parent segment"

  let ord := allSections.size + 1
  if ord > 8 then
    throw "total section count exceeds maximum 8"
  let sInfo : SectionInfo := {
    ordinal := ord
    sectName := sectName
    segName := segName
    addr := addr
    size := size
    offset := offset
    align := align
    reloff := reloff
    nreloc := nreloc
    flags := sFlags
  }
  allSections := allSections.push sInfo
  segSects := segSects.push sInfo
  sectVmRanges := sectVmRanges.push { label := s!"sect:{segName},{sectName}#{ord}", start := addr.toNat, size := size.toNat }
  pure (ForInStep.yield (allSections, sectVmRanges, segSects))

/-- Body of the `__TEXT` section-check loop of `validateHwx`. -/
def textSecBodyG (bs : ByteArray) (fileoff filesize vmaddr : UInt64) (sec : SectionInfo)
    (__s : Array ByteRange × Option SectionInfo × Option SectionInfo) :
    Except String (ForInStep (Array ByteRange × Option SectionInfo × Option SectionInfo)) := do
  let mut fileRanges := __s.fst
  let __s := __s.snd
  let mut textSection? := __s.fst
  let mut constSection? := __s.snd
  let alignBytes := 1 <<< sec.align.toNat
  if sec.offset.toNat % alignBytes != 0 then
    throw s!"__TEXT,{sec.sectName}: offset {toHex sec.offset.toNat} not aligned to 2^{sec.align}"
  if sec.offset.toUInt64 < fileoff ||
      sec.offset.toNat - fileoff.toNat != sec.addr.toNat - vmaddr.toNat ||
      sec.offset.toNat + sec.size.toNat > fileoff.toNat + filesize.toNat then
    throw s!"__TEXT,{sec.sectName}: file offset mismatch with parent __TEXT segment"
  if sec.sectName == "__text" then
    if textSection?.isSome then throw "duplicate __TEXT,__text section"
    let expectedFlags : UInt32 := if sec.nreloc > 0 then 0x128 else 0x28
    if sec.flags != expectedFlags then
      throw s!"__TEXT,__text flags {toHex sec.flags.toNat} != expected {toHex expectedFlags.toNat}"
    if sec.nreloc.toNat > maxTextSize / 4 then
      throw s!"__TEXT,__text nreloc {sec.nreloc} exceeds maximum"
    if sec.reloff.toNat > bs.size then
      throw s!"__TEXT,__text reloff {sec.reloff} exceeds file size"
    if sec.nreloc > 0 then
      fileRanges := fileRanges.push {
        label := "relocations"
        start := sec.reloff.toNat
        size := sec.nreloc.toNat * 8
      }
    textSection? := some sec
  else if sec.sectName == "__const" then
    if constSection?.isSome then throw "duplicate __TEXT,__const section"
    if sec.flags != 0x26 || sec.reloff != 0 || sec.nreloc != 0 then
      throw "__TEXT,__const must have flags=0x26 and reloff=nreloc=0"
    constSection? := some sec
  else
    throw s!"unexpected section '{sec.sectName}' in __TEXT"
  pure (ForInStep.yield (fileRanges, textSection?, constSection?))

/-- Load-command loop state of `validateHwx` (25 mutable variables, in declaration order). -/
abbrev CmdStateG (BR TD SS : Type) : Type :=
  Nat × Nat × Nat × Nat × Array SectionInfo × Array ByteRange × Array ByteRange × Array ByteRange ×
  Nat × Nat × Nat × Nat × UInt32 × Option SectionInfo × Option SectionInfo × Option SectionInfo ×
  Option SectionInfo × Option UInt64 × Array SS × Option (UInt32 × UInt32 × UInt32 × UInt32) ×
  Array BR × Array TD × Option (Nat × Nat) × Option String × Option UInt32

/-- The body of the main load-command loop of `validateHwx`. -/
def cmdBodyG (bs : ByteArray) (cmdEnd : Nat) (prof : TargetProfile) (ci : Nat) (__s : CmdStateG BR TD SS) :
    Except String (ForInStep (CmdStateG BR TD SS)) := do
  let mut cursor := __s.fst
  let __s := __s.snd
  let mut segCount := __s.fst
  let __s := __s.snd
  let mut nonGuardCount := __s.fst
  let __s := __s.snd
  let mut totalNonGuardVm := __s.fst
  let __s := __s.snd
  let mut allSections := __s.fst
  let __s := __s.snd
  let mut vmRanges := __s.fst
  let __s := __s.snd
  let mut sectVmRanges := __s.fst
  let __s := __s.snd
  let mut fileRanges := __s.fst
  let __s := __s.snd
  let mut pageZeroCount := __s.fst
  let __s := __s.snd
  let mut dataCount := __s.fst
  let __s := __s.snd
  let mut textCount := __s.fst
  let __s := __s.snd
  let mut kernCount := __s.fst
  let __s := __s.snd
  let mut textSegFlags := __s.fst
  let __s := __s.snd
  let mut textSection? := __s.fst
  let __s := __s.snd
  let mut constSection? := __s.fst
  let __s := __s.snd
  let mut kernSection? := __s.fst
  let __s := __s.snd
  let mut scratchSection? := __s.fst
  let __s := __s.snd
  let mut scratchVmSize? := __s.fst
  let __s := __s.snd
  let mut surfaceSegs := __s.fst
  let __s := __s.snd
  let mut symtab? := __s.fst
  let __s := __s.snd
  let mut bufRefs := __s.fst
  let __s := __s.snd
  let mut tensorDescs := __s.fst
  let __s := __s.snd
  let mut progDescLoc? := __s.fst
  let __s := __s.snd
  let mut ident? := __s.fst
  let mut noteVer? := __s.snd
  if cursor + 8 > cmdEnd then
    throw s!"load command {ci} truncated at offset {toHex cursor}"
  let cmd ← readU32LE bs cursor
  let cmdsize32 ← readU32LE bs (cursor + 4)
  let cmdsize := cmdsize32.toNat
  if cmdsize < 8 || cmdsize % 8 != 0 || cursor + cmdsize > cmdEnd then
    throw s!"load command {ci} (cmd={toHex cmd.toNat}): invalid cmdsize {toHex cmdsize} at {toHex cursor}"

  if cmd == lcSegment64 then
    if cmdsize < 72 then
      throw s!"LC_SEGMENT_64 at {toHex cursor}: cmdsize {cmdsize} < 72"
    let segName ← readFixedAscii bs (cursor + 8) 16 s!"segment name at {toHex cursor}"
    let vmaddr ← readU64LE bs (cursor + 0x18)
    let vmsize ← readU64LE bs (cursor + 0x20)
    let fileoff ← readU64LE bs (cursor + 0x28)
    let filesize ← readU64LE bs (cursor + 0x30)
    let maxprot ← readU32LE bs (cursor + 0x38)
    let initprot ← readU32LE bs (cursor + 0x3c)
    let nsects ← readU32LE bs (cursor + 0x40)
    let flags ← readU32LE bs (cursor + 0x44)

    if cmdsize != 72 + nsects.toNat * 80 then
      throw s!"segment '{segName}': cmdsize {cmdsize} != 72 + {nsects} * 80"
    if maxprot != initprot then
      throw s!"segment '{segName}': maxprot ({maxprot}) != initprot ({initprot})"
    if vmsize == 0 then
      throw s!"segment '{segName}': vmsize must be > 0"
    let _ ← addU64 vmaddr vmsize s!"segment '{segName}' VM range"

    segCount := segCount + 1
    if segCount > 8 then
      throw s!"segment count exceeds maximum 8"
    vmRanges := vmRanges.push { label := s!"seg:{segName}#{segCount}", start := vmaddr.toNat, size := vmsize.toNat }

    if segName != "__PAGEZERO" then
      nonGuardCount := nonGuardCount + 1
      if nonGuardCount > 7 then
        throw s!"non-guard segment count exceeds maximum 7"
      totalNonGuardVm := totalNonGuardVm + alignUp vmsize.toNat pageSize

    if filesize > 0 then
      let _ ← addU64 fileoff filesize s!"segment '{segName}' file range"
      fileRanges := fileRanges.push { label := s!"segfile:{segName}", start := fileoff.toNat, size := filesize.toNat }

    -- Parse sections belonging to this segment
    let segSects0 : Array SectionInfo := #[]
    let __s ← forIn [:nsects.toNat] (allSections, sectVmRanges, segSects0) (sectBodyG bs cursor segName vmaddr vmsize)
    allSections := __s.fst
    let __s := __s.snd
    sectVmRanges := __s.fst
    let segSects := __s.snd

    -- Per-segment validation
    if segName == "__PAGEZERO" then
      pageZeroCount := pageZeroCount + 1
      if pageZeroCount > 1 then throw "duplicate __PAGEZERO segment"
      if vmaddr != 0 || vmsize != pageSize.toUInt64 || fileoff != 0 || filesize != 0 ||
          initprot != 0 || nsects != 0 || flags != 4 then
        throw "__PAGEZERO segment header fields do not match required values"
    else if segName == "__DATA" then
      dataCount := dataCount + 1
      if dataCount > 1 then throw "duplicate __DATA segment"
      if vmaddr.toNat % pageSize != 0 || vmsize.toNat % pageSize != 0 || vmsize.toNat > maxSegmentVmSize then
        throw "__DATA segment VM address/size invalid"
      if fileoff != 0 || filesize != 0 || initprot != 3 || nsects != 1 || flags != 4 then
        throw "__DATA segment header fields invalid"
      let sec := segSects[0]!
      if sec.sectName != "__bss" || sec.flags != 0x25 || sec.addr != vmaddr ||
          sec.offset != 0 || sec.reloff != 0 || sec.nreloc != 0 then
        throw "__DATA section must be __bss with flags=0x25, addr=vmaddr, offset=reloff=nreloc=0"
      scratchSection? := some sec
      scratchVmSize? := some vmsize
    else if segName == "__TEXT" then
      textCount := textCount + 1
      if textCount > 1 then throw "duplicate __TEXT segment"
      if vmaddr.toNat % pageSize != 0 || vmsize.toNat > maxSegmentVmSize then
        throw "__TEXT segment VM address/size invalid"
      if fileoff.toNat % pageSize != 0 || filesize == 0 || filesize > vmsize then
        throw "__TEXT segment fileoff/filesize invalid"
      if initprot != 5 || nsects != 2 then
        throw "__TEXT segment must have prot=5 and nsects=2"
      if flags != 0 && flags != 4 then
        throw s!"__TEXT segment invalid flags {toHex flags.toNat}"
      if flags == 4 && dataCount == 0 then
        throw "__TEXT flags=4 requires __DATA scratch segment to appear before __TEXT"
      textSegFlags := flags

      let __s ← forIn segSects (fileRanges, textSection?, constSection?) (textSecBodyG bs fileoff filesize vmaddr)
      fileRanges := __s.fst
      let __s := __s.snd
      textSection? := __s.fst
      constSection? := __s.snd
      if textSection?.isNone || constSection?.isNone then
        throw "__TEXT must contain both __text and __const sections"
    else if segName == "__KERN_0" then
      kernCount := kernCount + 1
      if kernCount > 1 then throw "duplicate __KERN_0 segment"
      if vmaddr.toNat % pageSize != 0 || vmsize.toNat > maxSegmentVmSize then
        throw "__KERN_0 segment VM address/size invalid"
      if fileoff.toNat % pageSize != 0 || filesize == 0 || filesize > vmsize then
        throw "__KERN_0 segment fileoff/filesize invalid"
      if initprot != 1 || nsects != 1 || flags != 4 then
        throw "__KERN_0 segment must have prot=1, nsects=1, flags=4"
      let sec := segSects[0]!
      let alignBytes := 1 <<< sec.align.toNat
      if sec.sectName != "__kern_0" || sec.flags != 0x26 || sec.addr.toNat % 64 != 0 ||
          sec.size.toNat > maxSegmentVmSize || sec.reloff != 0 || sec.nreloc != 0 then
        throw "__KERN_0,__kern_0 section constraints violated"
      if sec.offset.toNat % alignBytes != 0 || sec.offset.toUInt64 < fileoff ||
          sec.offset.toNat - fileoff.toNat != sec.addr.toNat - vmaddr.toNat ||
          sec.offset.toNat + sec.size.toNat > fileoff.toNat + filesize.toNat then
        throw "__KERN_0,__kern_0 file offset mismatch"
      kernSection? := some sec
    else if segName == "__FVMLIB" then
      if vmaddr.toNat % pageSize != 0 || vmsize.toNat % pageSize != 0 || vmsize.toNat > maxSegmentVmSize then
        throw "__FVMLIB segment VM address/size invalid"
      if fileoff != 0 || filesize != 0 || (initprot != 1 && initprot != 2) || nsects != 1 || flags != 6 then
        throw "__FVMLIB segment header fields invalid"
      let sec := segSects[0]!
      if sec.addr != vmaddr || sec.offset != 0 || sec.reloff != 0 || sec.nreloc != 0 then
        throw "__FVMLIB section must have addr=vmaddr and offset=reloff=nreloc=0"
      if initprot == 1 then
        if sec.sectName != "__const" || sec.flags != 0x21 then
          throw "input __FVMLIB section must be __const with flags=0x21"
      else
        if sec.sectName != "__data" || sec.flags != 0x23 then
          throw "output __FVMLIB section must be __data with flags=0x23"
      surfaceSegs := surfaceSegs.push (mkSS initprot vmsize sec)
    else
      throw s!"unsupported segment name '{segName}'"

  else if cmd == lcSymtab then
    if symtab?.isSome then throw "duplicate LC_SYMTAB command"
    if cmdsize != 24 then throw s!"LC_SYMTAB cmdsize {cmdsize} != 24"
    let symoff ← readU32LE bs (cursor + 8)
    let nsyms ← readU32LE bs (cursor + 12)
    let stroff ← readU32LE bs (cursor + 16)
    let strsize ← readU32LE bs (cursor + 20)
    symtab? := some (symoff, nsyms, stroff, strsize)

  else if cmd == lcBufRef then
    if cmdsize != 32 then throw s!"buffer reference cmdsize {cmdsize} != 32"
    let offField ← readU64LE bs (cursor + 8)
    if offField != 0x18 then throw s!"buffer reference offset field {offField} != 0x18"
    let addr ← readU64LE bs (cursor + 16)
    let shortName ← readFixedAscii bs (cursor + 24) 8 "buffer ref short_name"
    if shortName.utf8ByteSize < 1 || shortName.utf8ByteSize > 7 then
      throw s!"buffer reference short_name '{shortName}' length must be 1..7"
    bufRefs := bufRefs.push (mkBR addr shortName)

  else if cmd == lcDescriptor then
    if cmdsize < 12 then throw s!"descriptor command at {toHex cursor} too small"
    let subtype ← readU32LE bs (cursor + 8)
    if subtype == descSubtypeTensor then
      if cmdsize < 0xd48 || cmdsize > 0x4000 then
        throw s!"tensor descriptor cmdsize {toHex cmdsize} out of range [0xd48, 0x4000]"
      let dirVal ← readU32LE bs (cursor + 0x14)
      let dir ← match SurfaceDirection.ofUInt32? dirVal with
        | some d => pure d
        | none => throw s!"tensor descriptor invalid direction {dirVal}"
      let n ← readU32LE bs (cursor + 0x28)
      let c ← readU32LE bs (cursor + 0x2c)
      let h ← readU32LE bs (cursor + 0x30)
      let w ← readU32LE bs (cursor + 0x34)
      let batchStride ← readU64LE bs (cursor + 0x50)
      let planeStride ← readU64LE bs (cursor + 0x58)
      let rowStride ← readU64LE bs (cursor + 0x60)
      let shortOff ← readU32LE bs (cursor + 0x7c)
      let (symName, symLen) ← readCString bs (cursor + 0xd3d) (cursor + cmdsize) "tensor symbol_name"
      if symLen < 1 || symLen > 255 then
        throw s!"tensor symbol_name '{symName}' length must be 1..255"
      if shortOff.toNat != 0xd3d + symLen + 1 then
        throw s!"tensor shortoff {toHex shortOff.toNat} != {toHex (0xd3d + symLen + 1)}"
      let (shortName, shortLen) ← readCString bs (cursor + shortOff.toNat) (cursor + cmdsize) "tensor short_name"
      if shortLen < 1 || shortLen > 7 then
        throw s!"tensor short_name '{shortName}' length must be 1..7"
      -- Exact byte-for-byte check (verifies all fixed constants and zeroed reserved bytes)
      let expected ← buildTensorDescriptor dir n c h w batchStride planeStride rowStride symName shortName (some cmdsize)
      let actual ← readSlice bs cursor cmdsize
      checkBytesEqual actual expected s!"tensor descriptor '{shortName}'"
      tensorDescs := tensorDescs.push (mkTD cursor cmdsize dir n c h w batchStride planeStride rowStride symName shortName)
    else if subtype == descSubtypeProgram then
      if progDescLoc?.isSome then throw "duplicate program descriptor"
      if cmdsize != progDescLinearSize && cmdsize != progDescScratchSize then
        throw s!"program descriptor cmdsize {toHex cmdsize} must be 0x8a0 or 0x8c0"
      progDescLoc? := some (cursor, cmdsize)
    else
      throw s!"unsupported descriptor subtype {subtype}"

  else if cmd == lcIdent then
    if ident?.isSome then throw "duplicate LC_IDENT command"
    if cmdsize <= 8 || cmdsize > 4096 then
      throw s!"LC_IDENT cmdsize {cmdsize} out of range (8, 4096]"
    let s ← readFixedAscii bs (cursor + 8) (cmdsize - 8) "LC_IDENT"
    ident? := some s

  else if cmd == lcNote then
    if !prof.allowNoteVersion then
      throw s!"LC_NOTE is not allowed on {prof.name}"
    if noteVer?.isSome then throw "duplicate LC_NOTE command"
    if cmdsize != 48 then throw s!"LC_NOTE cmdsize {cmdsize} != 48"
    let noteName ← readFixedAscii bs (cursor + 8) 16 "LC_NOTE name"
    let noteOff ← readU64LE bs (cursor + 24)
    let noteSize ← readU64LE bs (cursor + 32)
    let ver ← readU32LE bs (cursor + 40)
    let pad ← readU32LE bs (cursor + 44)
    if noteName != "rt.version" || noteOff != 40 || noteSize != 4 || pad != 0 then
      throw "LC_NOTE payload does not match required rt.version format"
    noteVer? := some ver

  else
    throw s!"unsupported load command {toHex cmd.toNat} at {toHex cursor}"

  cursor := cursor + cmdsize
  pure (ForInStep.yield (cursor, segCount, nonGuardCount, totalNonGuardVm, allSections, vmRanges, sectVmRanges, fileRanges, pageZeroCount, dataCount, textCount, kernCount, textSegFlags, textSection?, constSection?, kernSection?, scratchSection?, scratchVmSize?, surfaceSegs, symtab?, bufRefs, tensorDescs, progDescLoc?, ident?, noteVer?))

/-- Body of the input/output surface counting loop of `validateHwx`. -/
def protBodyG (s : SS) (__s : Nat × Nat) : Except String (ForInStep (Nat × Nat)) := do
  let mut inCount := __s.fst
  let mut outCount := __s.snd
  if (ssProt s) == 1 then inCount := inCount + 1
  else if (ssProt s) == 2 then outCount := outCount + 1
  pure (ForInStep.yield (inCount, outCount))

/-- Body of the buffer-reference check loop (§5) of `validateHwx`. -/
def bufBodyG (bufRefs : Array BR) (surfaceSegs : Array SS) (i : Nat) (__s : Array String) :
    Except String (ForInStep (Array String)) := do
  let mut seenBufShorts := __s
  let br := bufRefs[i]!
  let ss := surfaceSegs[i]!
  if (brAddr br) != (ssSect ss).addr then
    throw s!"buffer ref {i} addr {toHex (brAddr br).toNat} != surface[{i}].addr {toHex (ssSect ss).addr.toNat}"
  if seenBufShorts.contains (brShort br) then
    throw s!"duplicate buffer ref short_name '{(brShort br)}'"
  seenBufShorts := seenBufShorts.push (brShort br)
  pure (ForInStep.yield seenBufShorts)

/-- Body of the tensor-descriptor uniqueness loop (§5) of `validateHwx`. -/
def tdBodyG (td : TD) (__s : Array String × Array String) :
    Except String (ForInStep (Array String × Array String)) := do
  let mut seenTensorShorts := __s.fst
  let mut seenTensorSyms := __s.snd
  if seenTensorShorts.contains (tdShort td) then
    throw s!"duplicate tensor descriptor short_name '{(tdShort td)}'"
  if seenTensorSyms.contains (tdSym td) then
    throw s!"duplicate tensor descriptor symbol_name '{(tdSym td)}'"
  seenTensorShorts := seenTensorShorts.push (tdShort td)
  seenTensorSyms := seenTensorSyms.push (tdSym td)
  pure (ForInStep.yield (seenTensorShorts, seenTensorSyms))

/-- Body of the surface-validation loop (§5) of `validateHwx`. -/
def valBodyG (bufRefs : Array BR) (surfaceSegs : Array SS) (tensorDescs : Array TD) (i : Nat)
    (__s : Array ValidatedSurface) : Except String (ForInStep (Array ValidatedSurface)) := do
  let validatedSurfaces := __s
  let br := bufRefs[i]!
  let ss := surfaceSegs[i]!
  have __do_jp := fun td => do
      if (tdDir td).toUInt32 != (ssProt ss) then
        throw s!"surface '{(brShort br)}': tensor direction {(tdDir td).toUInt32} != segment prot {(ssProt ss)}"
      if (tdN td) == 0 || (tdC td) == 0 || (tdH td) == 0 || (tdW td) == 0 then
        throw s!"surface '{(brShort br)}': zero tensor dimension"
      let minRow ← mulU64 (tdW td).toUInt64 2 s!"surface '{(brShort br)}' minRow"
      if (tdRS td) < minRow then
        throw s!"surface '{(brShort br)}': row_stride {(tdRS td)} < width * 2 ({minRow})"
      let minPlane ← mulU64 (tdH td).toUInt64 (tdRS td) s!"surface '{(brShort br)}' minPlane"
      if (tdPS td) < minPlane then
        throw s!"surface '{(brShort br)}': plane_stride {(tdPS td)} < height * row_stride ({minPlane})"
      let minBatch ← mulU64 (tdC td).toUInt64 (tdPS td) s!"surface '{(brShort br)}' minBatch"
      if (tdBS td) < minBatch then
        throw s!"surface '{(brShort br)}': batch_stride {(tdBS td)} < channels * plane_stride ({minBatch})"
      let span ← mulU64 (tdN td).toUInt64 (tdBS td) s!"surface '{(brShort br)}' span"
      if span == 0 || span > (ssSect ss).size || (ssSect ss).size > (ssVm ss) then
        throw s!"surface '{(brShort br)}': span ({span}) > section.size ({(ssSect ss).size}) or vmsize ({(ssVm ss)})"
      let validatedSurfaces := validatedSurfaces.push {
        shortName := (brShort br)
        symbolName := (tdSym td)
        direction := (tdDir td)
        n := (tdN td)
        channels := (tdC td)
        height := (tdH td)
        width := (tdW td)
        rowStride := (tdRS td)
        planeStride := (tdPS td)
        batchStride := (tdBS td)
        span := span
        sect := (ssSect ss)
        vmSize := (ssVm ss)
      }
      pure (ForInStep.yield validatedSurfaces)
  m9 (fun _ => Except String (ForInStep (Array ValidatedSurface)))
    (tensorDescs.find? (fun t => (tdShort t) == (brShort br)))
    (fun t => pure t >>= fun td => __do_jp td)
    (fun _ => throw s!"no tensor descriptor matching buffer ref '{(brShort br)}'" >>= fun td => __do_jp td)

/-- The tail of `validateHwx` (§6 symtab, §8 task stream, §4 program descriptor, §9 relocations, result). -/
def tailG (bs : ByteArray) (target : Target) (prof : TargetProfile) (symoff nsyms stroff strsize : UInt32)
    (allSections : Array SectionInfo) (validatedSurfaces : Array ValidatedSurface)
    (textSec constSec : SectionInfo) (kernSection? scratchSection? : Option SectionInfo)
    (scratchVmSize? : Option UInt64) (progDescLoc? : Option (Nat × Nat)) (hasScratch : Bool)
    (ident? : Option String) (noteVer? : Option UInt32) : Except String HwxInfo := do
  -- §6 Validate symbol table & string table
  let firstStrByte ← readU8 bs stroff.toNat
  if firstStrByte != 0 then
    throw s!"string table byte at stroff ({toHex stroff.toNat}) must be 0x00"
  let strEnd := stroff.toNat + strsize.toNat
  let mut symMap : Array (String × UInt8 × UInt8 × UInt64) := #[]
  let mut seenSymNames : Array String := #[]
  for si in [:nsyms.toNat] do
    let eOff := symoff.toNat + si * 16
    let nStrx ← readU32LE bs eOff
    let nType ← readU8 bs (eOff + 4)
    let nSect ← readU8 bs (eOff + 5)
    let nValue ← readU64LE bs (eOff + 8)
    if nStrx >= strsize then
      throw s!"symbol {si}: n_strx {nStrx} >= strsize {strsize}"
    let (name, len) ← readCString bs (stroff.toNat + nStrx.toNat) strEnd s!"symbol {si}"
    if len < 1 || len > 255 then
      throw s!"symbol {si}: string length {len} not in 1..255"
    if seenSymNames.contains name then
      throw s!"duplicate symbol name '{name}'"
    seenSymNames := seenSymNames.push name

    if (nType &&& 0xfe) == 0x0e then
      if nSect == 0 || nSect.toNat > allSections.size then
        throw s!"symbol '{name}': n_sect {nSect} out of range 1..{allSections.size}"
      let sec := allSections[nSect.toNat - 1]!
      let secEnd ← addU64 sec.addr sec.size s!"symbol '{name}' section end"
      let inRange :=
        if prof.allowEndSymbolValue then
          sec.addr <= nValue && nValue <= secEnd
        else
          sec.addr <= nValue && nValue < secEnd
      if !inRange then
        throw s!"symbol '{name}': n_value {toHex nValue.toNat} outside section {nSect}"
    else if prof.allowStabSymbols && (nType == 0x20 || nType == 0x80) then
      if nSect != 0 || nValue != 0 then
        throw s!"{prof.name} stab symbol '{name}' must have n_sect=0 and n_value=0"
    else
      throw s!"symbol '{name}': invalid n_type {toHex nType.toNat}"

    symMap := symMap.push (name, nType, nSect, nValue)

  for surf in validatedSurfaces do
    match symMap.find? (fun (nm, _, _, _) => nm == surf.shortName) with
    | none => throw s!"surface short_name '{surf.shortName}' missing from symbol table"
    | some (_, nType, nSect, nVal) =>
      if (nType &&& 0xfe) != 0x0e || nSect.toNat != surf.sect.ordinal || nVal != surf.sect.addr then
        throw s!"surface symbol '{surf.shortName}' does not match section ordinal {surf.sect.ordinal} and addr {toHex surf.sect.addr.toNat}"

  -- §8 Validate task stream
  let textBytes ← readSlice bs textSec.offset.toNat textSec.size.toNat
  let tsInfo ← validateTaskStream target textBytes

  -- §4 Validate program descriptor exact byte-for-byte
  let (pdOff, pdSize) ← match progDescLoc? with
    | some loc => pure loc
    | none => throw "missing required program descriptor"
  if hasScratch && pdSize != progDescScratchSize then
    throw s!"scratch-backed HWX must use 0x8c0 program descriptor, got {toHex pdSize}"
  if !hasScratch && pdSize != progDescLinearSize then
    throw s!"linear HWX must use 0x8a0 program descriptor, got {toHex pdSize}"
  let pdActual ← readSlice bs pdOff pdSize
  let barTableOff ←
    if prof.allowSlot5BarTable then
      let slot5 ← readU64LE pdActual 0x60
      pure (if slot5 != 0 then 0x60 else 0x70)
    else
      pure 0x70

  let records ← readU32LE pdActual 0x860
  if records.toNat < 1 || records.toNat > tsInfo.recordLimit then
    throw s!"program descriptor records {records} out of range 1..{tsInfo.recordLimit}"

  let totalSurfVm := validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0
  let (usable?, workHint) ←
    if hasScratch then
      let u ← readU32LE pdActual 0x858
      let scSec := scratchSection?.get!
      if u == 0 || u.toUInt64 > scSec.size then
        throw s!"program descriptor scratch usable {u} out of range 1..{scSec.size}"
      let wh ← readU32LE pdActual 0x8b0
      pure (some u, wh)
    else
      let wh ← readU32LE pdActual 0x890
      pure (none, wh)
  if workHint.toNat > totalSurfVm then
    throw s!"program descriptor work_hint {workHint} exceeds sum of surface vmsizes {totalSurfVm}"

  let pdExpected ← buildProgramDescriptor
    textSec.addr constSec.addr
    (scratchSection?.map (·.addr))
    (validatedSurfaces.map (·.sect.addr))
    (kernSection?.map (·.addr))
    barTableOff
    (textSec.size / 4).toUInt32
    tsInfo.taskCount.toUInt32
    records
    workHint
    usable?
  checkBytesEqual pdActual pdExpected "program descriptor"

  -- §9 Validate relocations
  let mut relocPatches : Array UInt32 := #[]
  if textSec.nreloc > 0 then
    let kSec ← match kernSection? with
      | some k => pure k
      | none => throw "__TEXT,__text has relocations but __KERN_0,__kern_0 is missing"
    if kSec.size == 0 then
      throw "__KERN_0,__kern_0 size must be > 0 for relocations"
    if textSec.nreloc.toNat > textSec.size.toNat / 4 then
      throw s!"relocation count {textSec.nreloc} exceeds text.size / 4"
    for ri in [:textSec.nreloc.toNat] do
      let rOff := textSec.reloff.toNat + ri * 8
      let patch ← readU32LE bs rOff
      let info ← readU32LE bs (rOff + 4)
      if patch.toNat % 4 != 0 || patch.toNat + 4 > textSec.size.toNat then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} misaligned or out of bounds"
      if relocPatches.contains patch then
        throw s!"relocation {ri}: duplicate patch offset {toHex patch.toNat}"
      if !tsInfo.isPayloadSite patch.toNat then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} does not target a register-record payload word"
      let rType := info >>> 24
      let rOrd := (info &&& 0xffffff).toNat
      if rType != 7 || rOrd != kSec.ordinal then
        throw s!"relocation {ri}: info {toHex info.toNat} does not match type=7, ordinal={kSec.ordinal}"
      let addend ← readU32LE textBytes patch.toNat
      if addend.toUInt64 >= kSec.size then
        throw s!"relocation {ri}: addend {toHex addend.toNat} >= kernel size {toHex kSec.size.toNat}"
      let _ ← addU64 kSec.addr addend.toUInt64 s!"relocation {ri} target"
      relocPatches := relocPatches.push patch

  pure {
    target := target
    textSection := textSec
    constSection := constSec
    kernelSection := kernSection?
    scratchSection := scratchSection?
    scratchVmSize := scratchVmSize?
    scratchUsable := usable?
    surfaces := validatedSurfaces
    programDescOffset := pdOff
    programDescSize := pdSize
    programDescBytes := pdActual
    barTableOffset := barTableOff
    taskStream := tsInfo
    records := records
    workHint := workHint
    relocCount := textSec.nreloc.toNat
    relocPatchOffsets := relocPatches
    ident := ident?
    noteVersion := noteVer?
  }

/-- Everything in `validateHwx` after the main load-command loop. -/
def postLoopG (bs : ByteArray) (target : Target) (prof : TargetProfile) (cmdEnd : Nat) (__s : CmdStateG BR TD SS) :
    Except String HwxInfo := do
  let cursor := __s.fst
  let __s := __s.snd
  let __s := __s.snd
  let __s := __s.snd
  let totalNonGuardVm := __s.fst
  let __s := __s.snd
  let allSections := __s.fst
  let __s := __s.snd
  let vmRanges := __s.fst
  let __s := __s.snd
  let sectVmRanges := __s.fst
  let __s := __s.snd
  let mut fileRanges := __s.fst
  let __s := __s.snd
  let pageZeroCount := __s.fst
  let __s := __s.snd
  let __s := __s.snd
  let textCount := __s.fst
  let __s := __s.snd
  let __s := __s.snd
  let textSegFlags := __s.fst
  let __s := __s.snd
  let textSection? := __s.fst
  let __s := __s.snd
  let constSection? := __s.fst
  let __s := __s.snd
  let kernSection? := __s.fst
  let __s := __s.snd
  let scratchSection? := __s.fst
  let __s := __s.snd
  let scratchVmSize? := __s.fst
  let __s := __s.snd
  let surfaceSegs := __s.fst
  let __s := __s.snd
  let symtab? := __s.fst
  let __s := __s.snd
  let bufRefs := __s.fst
  let __s := __s.snd
  let tensorDescs := __s.fst
  let __s := __s.snd
  let progDescLoc? := __s.fst
  let __s := __s.snd
  let ident? := __s.fst
  let noteVer? := __s.snd

  if cursor != cmdEnd then
    throw s!"load command cursor {toHex cursor} != expected end {toHex cmdEnd}"

  -- Required segment checks
  if pageZeroCount != 1 then throw "missing required __PAGEZERO segment"
  if textCount != 1 then throw "missing required __TEXT segment"
  let textSec := textSection?.get!
  let constSec := constSection?.get!

  -- Check __TEXT flags against presence of __DATA scratch
  let hasScratch := scratchSection?.isSome
  if hasScratch then
    if textSegFlags != 4 && !(prof.allowZeroScratchTextFlags && textSegFlags == 0) then
      throw s!"{prof.name} __TEXT flags {textSegFlags} invalid when __DATA scratch is present"
  else
    if textSegFlags != 0 then
      throw s!"__TEXT flags must be 0 when no __DATA scratch is present, got {textSegFlags}"

  -- Surface segment count checks
  if surfaceSegs.size < 2 || surfaceSegs.size > 4 then
    throw s!"surface segment count {surfaceSegs.size} must be in 2..4"
  let inCount0 := 0
  let outCount0 := 0
  let __s ← forIn surfaceSegs (inCount0, outCount0) (protBodyG ssProt)
  let inCount : Nat := __s.fst
  let outCount : Nat := __s.snd
  if inCount < 1 then
    throw "HWX must contain at least 1 input surface"
  if outCount != 1 then
    throw s!"HWX must contain exactly 1 output surface, got {outCount}"

  -- Total non-guard VM size check
  if totalNonGuardVm > maxTotalNonGuardVmSize then
    throw s!"sum of 16 KiB-rounded non-guard segment sizes ({totalNonGuardVm}) exceeds 512 MiB"

  -- Symbol table range checks
  let (symoff, nsyms, stroff, strsize) ← match symtab? with
    | some st => pure st
    | none => throw "missing required LC_SYMTAB command"
  if nsyms < 1 || nsyms.toNat > maxSymtabSyms then
    throw s!"LC_SYMTAB nsyms {nsyms} out of range 1..{maxSymtabSyms}"
  if strsize < 1 || strsize.toNat > maxStrtabSize then
    throw s!"LC_SYMTAB strsize {strsize} out of range 1..{maxStrtabSize}"
  fileRanges := fileRanges.push { label := "symtab", start := symoff.toNat, size := nsyms.toNat * 16 }
  fileRanges := fileRanges.push { label := "strtab", start := stroff.toNat, size := strsize.toNat }

  -- Global disjointness checks
  checkRangesDisjoint vmRanges "segment VM"
  checkRangesDisjoint sectVmRanges "section VM"
  checkRangesDisjoint fileRanges "file range" (minStart := cmdEnd) (maxEnd := some bs.size)

  -- §5 Match buffer references and tensor descriptors to surfaces
  if bufRefs.size != surfaceSegs.size then
    throw s!"buffer ref count {bufRefs.size} != surface count {surfaceSegs.size}"
  if tensorDescs.size != surfaceSegs.size then
    throw s!"tensor descriptor count {tensorDescs.size} != surface count {surfaceSegs.size}"

  let seenBufShorts0 : Array String := #[]
  let __s ← forIn [:surfaceSegs.size] seenBufShorts0 (bufBodyG iBR iSS brAddr brShort ssSect bufRefs surfaceSegs)
  have _seenBufShorts : Array String := __s

  let seenTensorShorts0 : Array String := #[]
  let seenTensorSyms0 : Array String := #[]
  let __s ← forIn tensorDescs (seenTensorShorts0, seenTensorSyms0) (tdBodyG tdSym tdShort)
  have _seenTensorShorts : Array String := __s.fst
  have _seenTensorSyms : Array String := __s.snd

  let validatedSurfaces0 : Array ValidatedSurface := #[]
  let __s ← forIn [:surfaceSegs.size] validatedSurfaces0
    (valBodyG iBR iSS brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9 bufRefs surfaceSegs tensorDescs)
  let validatedSurfaces : Array ValidatedSurface := __s

  tailG bs target prof symoff nsyms stroff strsize allSections validatedSurfaces textSec constSec
    kernSection? scratchSection? scratchVmSize? progDescLoc? hasScratch ident? noteVer?

def validateHwxG (bs : ByteArray) : Except String HwxInfo := do
  -- §1 File Header
  if bs.size < 32 || bs.size > maxFileSize then
    throw s!"HWX file size {bs.size} out of range [32, {maxFileSize}]"
  let magic ← readU32LE bs 0x00
  if magic != hwxMagic then
    throw s!"bad HWX magic: got {toHex magic.toNat}, expected {toHex hwxMagic.toNat}"
  let cpuType ← readU32LE bs 0x04
  if cpuType != hwxCpuType then
    throw s!"bad CPU type: got {toHex cpuType.toNat}, expected {toHex hwxCpuType.toNat}"
  let cpuSubtype ← readU32LE bs 0x08
  let target ← match Target.ofCpuSubtype? cpuSubtype with
    | some t => pure t
    | none => throw s!"unsupported CPU subtype {cpuSubtype} (expected 7 for H16 or 9 for H17)"
  let prof := target.profile
  let fileType ← readU32LE bs 0x0c
  if fileType != hwxFileType then
    throw s!"bad file type: got {fileType}, expected {hwxFileType}"
  let ncmds ← readU32LE bs 0x10
  if ncmds < 1 || ncmds > 64 then
    throw s!"ncmds {ncmds} out of range 1..64"
  let sizeofcmds ← readU32LE bs 0x14
  let cmdEnd := 32 + sizeofcmds.toNat
  if cmdEnd > bs.size then
    throw s!"load command stream end {cmdEnd} exceeds file size {bs.size}"
  let headerFlags ← readU32LE bs 0x18
  if headerFlags != hwxHeaderFlags then
    throw s!"bad header flags: got {toHex headerFlags.toNat}, expected {toHex hwxHeaderFlags.toNat}"
  let reserved ← readU32LE bs 0x1c
  if reserved != 0 then
    throw s!"non-zero header reserved word {toHex reserved.toNat}"

  -- §2 & §3 Walk load commands
  let cursor := 32
  let segCount := 0
  let nonGuardCount := 0
  let totalNonGuardVm : Nat := 0
  let allSections : Array SectionInfo := #[]
  let vmRanges : Array ByteRange := #[]
  let sectVmRanges : Array ByteRange := #[]
  let fileRanges : Array ByteRange := #[]

  let pageZeroCount := 0
  let dataCount := 0
  let textCount := 0
  let kernCount := 0
  let textSegFlags : UInt32 := 0
  let textSection? : Option SectionInfo := none
  let constSection? : Option SectionInfo := none
  let kernSection? : Option SectionInfo := none
  let scratchSection? : Option SectionInfo := none
  let scratchVmSize? : Option UInt64 := none
  let surfaceSegs : Array SS := #[]

  let symtab? : Option (UInt32 × UInt32 × UInt32 × UInt32) := none
  let bufRefs : Array BR := #[]
  let tensorDescs : Array TD := #[]
  let progDescLoc? : Option (Nat × Nat) := none
  let ident? : Option String := none
  let noteVer? : Option UInt32 := none

  let __s ← forIn [:ncmds.toNat] (cursor, segCount, nonGuardCount, totalNonGuardVm, allSections, vmRanges, sectVmRanges, fileRanges, pageZeroCount, dataCount, textCount, kernCount, textSegFlags, textSection?, constSection?, kernSection?, scratchSection?, scratchVmSize?, surfaceSegs, symtab?, bufRefs, tensorDescs, progDescLoc?, ident?, noteVer?)
    (cmdBodyG mkBR mkTD mkSS bs cmdEnd prof)
  postLoopG iBR iSS brAddr brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9 bs target prof cmdEnd __s

end Generic

end Vane.Proofs.C5HwxRoundTrip
