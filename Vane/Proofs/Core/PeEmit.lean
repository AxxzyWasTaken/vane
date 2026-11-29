import Vane.Proofs.Core.Decode
import Vane.Proofs.Core.EmitSingle
import Vane.Proofs.Core.PeWrites
import Vane.Spec.Semantics

/-!
# What `compilePe` emits for a unary op

`compilePe_unary_emits` turns a successful `compilePe target op d ov = .ok c` with
`op = abs` or `op = square` into explicit data (`PeUnaryEmitted`):

* the tiling used and its legality;
* `c.info`: the input and output surfaces with the `makeFp16Surface` layout of `d`, no kernel,
  no scratch, no relocations, and the BAR slots that resolve to the two surfaces;
* the text section of `c.hwx` and its decoding: exactly one task, with header `peTaskHeader`
  and register writes `peUnaryWrites target op d t`.

The proof composes facts that are each established once: `compilePe` as a pipeline
(`compilePe_unary_eq`), the lowered task (`PeLower`), `emitProgram` on one task (`EmitSingle`),
the packed records (`PeWrites`), the container round trip (`Hwx/RoundTrip`) and the single-task
stream round trip (`Decode`).

What is and is not preserved from the lowered task to the decoded task: every register write
keeps its address, value and BAR slot; plain writes come out in ascending address order, BAR
records after them in emission order. A decoded write's `payloadOffset` and `recordLen` depend
on how the packer grouped writes into records and are not fixed here (`Decode` pins them to the
model encoder `encodeRecordList`). The header is the encoded header unchanged: the encoder
re-stamps the word-count field of word 0 with the value it already holds. The stream has no
zero blocks, so nothing is dropped by the decoder.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Program
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Proofs.HwxRoundTrip

/-! ## `compilePe` as a pipeline -/

/-- The tiling `compilePe` uses: a validated override, or the chooser's result. -/
def peSelectTiling (target : Target) (d : TensorDims) : Option PeTiling → Except String PeTiling
  | some t => do validatePeTiling target d d none t; pure t
  | none => choosePeTiling target d d none

/-- The program `compilePe` hands to `emitProgram` for a one-source task. -/
def peProgramSpec (target : Target) (td : TaskDesc) (sX sY : SurfaceSpec) : ProgramSpec :=
  { target := target, surfaces := #[sX, sY], tasks := #[td], kernel := none, scratch := none,
    constants := zeroBytes textConstBytes, ident := some "vane" }

/-- `compilePe` on a unary op, with the geometry resolved and the surface match reduced. -/
theorem compilePe_unary_eq (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling)
    (hop : op = .abs ∨ op = .square) :
    compilePe target op d ov = (do
      validateTensorDims d "input"
      let tiling ← peSelectTiling target d ov
      let taskDesc ← lowerPeTask target op d d none 6 none tiling
      let sX ← makeFp16Surface target "x" "input_x" .input d.c d.h d.w
      let sY ← makeFp16Surface target "y" "output_y" .output d.c d.h d.w
      let emitted ← emitProgram (peProgramSpec target taskDesc sX sY)
      let _ ← verifyHwxTasks emitted.hwx emitted.info (requireKnownTask := true)
      pure {
        target := target, op := op, outDims := d, tiling := tiling,
        direct := (computePeL2Layout target d d none tiling).direct,
        l2UseBytes := (computePeL2Layout target d d none tiling).l2UseBytes,
        hwx := emitted.hwx, info := emitted.info, sections := emitted.sections }) := by
  unfold compilePe resolvePeGeometry peSelectTiling
  rcases hop with rfl | rfl <;> rcases ov with _ | t <;> simp only [bind_assoc, pure_bind] <;> rfl

/-! ## The emitted container -/

/-- An I/O surface of the compiled program: the `makeFp16Surface` layout of `d`
    (`Vane.Spec.surfRow`, `surfPlane`, `surfSpan`), with its span inside its section. -/
structure PeSurface (d : TensorDims) (name : String) (dir : SurfaceDirection) (s : ValidatedSurface) :
    Prop where
  shortName : s.shortName = name
  direction : s.direction = dir
  n : s.n = 1
  channels : s.channels.toNat = d.c
  height : s.height.toNat = d.h
  width : s.width.toNat = d.w
  rowStride : s.rowStride.toNat = surfRow d
  planeStride : s.planeStride.toNat = surfPlane d
  batchStride : s.batchStride.toNat = surfSpan d
  span : s.span.toNat = surfSpan d
  span_le_sect : s.span ≤ s.sect.size

/-- A validated surface that agrees with `makeFp16Surface`'s result on the round-trip fields
    has the `PeSurface` layout. -/
theorem peSurface_of_roundTrip (target : Target) (d : TensorDims) (name sym : String)
    (dir : SurfaceDirection) (sp : SurfaceSpec) (vs : ValidatedSurface)
    (hSp : makeFp16Surface target name sym dir d.c d.h d.w = .ok sp)
    (hF : vs.shortName = sp.shortName ∧ vs.symbolName = sp.symbolName ∧ vs.direction = sp.direction ∧
      vs.n = sp.n ∧ vs.channels = sp.channels ∧ vs.height = sp.height ∧ vs.width = sp.width ∧
      vs.rowStride = sp.rowStride ∧ vs.planeStride = sp.planeStride ∧ vs.batchStride = sp.batchStride)
    (hS : vs.span.toNat = sp.n.toNat * sp.batchStride.toNat ∧ vs.span ≤ vs.sect.size) :
    PeSurface d name dir vs := by
  obtain ⟨h1, h2, _, hc, hh, hw, hal, rfl⟩ := (makeFp16Surface_ok_iff target name sym dir d.c d.h d.w sp).mp hSp
  obtain ⟨f1, _, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hF
  have hge := Vane.Proofs.alignUp_ge (d.c * (d.h * alignUp (2 * d.w) dmaLineBytes)) pageSize
  have hRow : alignUp (2 * d.w) dmaLineBytes ≤ d.h * alignUp (2 * d.w) dmaLineBytes :=
    Nat.le_mul_of_pos_left _ h2
  have hPlane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ d.c * (d.h * alignUp (2 * d.w) dmaLineBytes) :=
    Nat.le_mul_of_pos_left _ h1
  have hBatch : (d.c * (d.h * alignUp (2 * d.w) dmaLineBytes)).toUInt64.toNat =
      d.c * (d.h * alignUp (2 * d.w) dmaLineBytes) := u64_toNat_of_le _ (by omega)
  refine ⟨f1, f3, f4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS.2⟩
  · rw [f5]; exact u32_toNat_of_le _ hc
  · rw [f6]; exact u32_toNat_of_le _ hh
  · rw [f7]; exact u32_toNat_of_le _ hw
  · rw [f8]; exact u64_toNat_of_le _ (by omega)
  · rw [f9]; exact u64_toNat_of_le _ (by omega)
  · rw [f10]; exact hBatch
  · rw [hS.1]
    simp only [fp16Surface, UInt32.toNat_one, Nat.one_mul]
    exact hBatch

/-- What `emitProgram` did for a unary PE task: packed its writes into records, encoded the
    `peTaskHeader` for their word count, and emitted and re-validated the container. -/
theorem emitProgram_peUnary_elim (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (sX sY : SurfaceSpec) (e : EmittedProgram)
    (h : emitProgram (peProgramSpec target (peUnaryTaskDesc target op d t) sX sY) = .ok e) :
    ∃ (plainRecs barRecs : Array RegRecord) (nWords : Nat),
      packTaskRecordsSplit (peUnaryPlain target op d t) (peUnaryBar target d t) = .ok (plainRecs, barRecs) ∧
      nWords = 9 + recordWordsCount (plainRecs ++ barRecs) ∧ 9 ≤ nWords ∧
      emitHwx (programOfSpec (peProgramSpec target (peUnaryTaskDesc target op d t) sX sY)
        (singleTaskStream target (peTaskHeader target nWords) (plainRecs ++ barRecs))) = .ok e.hwx ∧
      validateHwx e.hwx = .ok e.info := by
  rw [emitProgram_single_eq _ (peUnaryTaskDesc target op d t) 0 rfl rfl rfl rfl] at h
  obtain ⟨⟨plainRecs, barRecs⟩, hPack, h⟩ := except_bind_ok_elim h
  obtain ⟨header, hHdr, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨hwx, hHwx, h⟩ := except_bind_ok_elim h
  obtain ⟨info, hInfo, h⟩ := except_bind_ok_elim h
  obtain ⟨secs, _, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain rfl := Except.ok.inj h
  have hOv : header4Override (peUnaryTaskDesc target op d t) = none := by
    simp [header4Override, peUnaryTaskDesc]
  rw [hOv] at hHdr
  obtain ⟨hn9, _, rfl⟩ := (encodeTaskHeaderMulti_single_pe target _ header).mp hHdr
  exact ⟨plainRecs, barRecs, _, hPack, rfl, hn9, hHwx, hInfo⟩

/-! ## The decoded task -/

theorem u32_and_or_self (a m : UInt32) : (a &&& m) ||| a = a := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp
  exact fun h _ => h

/-- `stampWords` leaves a header word 0 unchanged when its word-count field already holds `n`
    and its other bits are zero. -/
theorem stampWords_shift (n : Nat) (hn : n ≤ 0x7ff) :
    stampWords (n.toUInt32 <<< 16) n = n.toUInt32 <<< 16 := by
  have hx : n.toUInt32 &&& 0x7ff = n.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, u32_toNat_of_le n (by unfold maxU32Nat; omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 11) (by omega)
  unfold stampWords
  rw [hx, u32_and_or_self]

/-- The single-task round trip for a task whose header is `peTaskHeader` of its own word count:
    the decoded header is that header unchanged. -/
theorem decodeTaskStream_peTask (target : Target) (nWords : Nat) (recs : Array RegRecord)
    (enc : EncodedTaskStream) (hn : nWords = 9 + recordWordsCount recs)
    (hEnc : encodeTaskStream target (singleTaskStream target (peTaskHeader target nWords) recs) = .ok enc) :
    ∃ ws : List DecodedWrite, nWords ≤ 0x7ff ∧ enc.bytes.size = 16 + 4 * nWords ∧
      decodeTaskStream target enc.bytes = .ok #[{
        taskIndex := 0, startOffset := 16, header := peTaskHeader target nWords, writes := ws.toArray }] ∧
      ws.map writeKey = recs.toList.flatMap recKeys := by
  obtain ⟨ws, n', hn', hle, hsz, _, hdec, hkeys⟩ :=
    decodeTaskStream_encodeTaskStream_single target _ (peTaskHeader target nWords) recs enc rfl hEnc
  rw [← hn] at hn'
  subst hn'
  have hHdr : (peTaskHeader target n').set! 0 (stampWords (peTaskHeader target n')[0]! n') =
      peTaskHeader target n' := by
    simp [peTaskHeader, stampWords_shift n' hle]
  rw [hHdr] at hdec
  exact ⟨ws, hle, hsz, hdec, hkeys⟩

/-! ## The foundation theorem -/

/-- What the container `hwx` with validated summary `info` holds when it was emitted for the
    unary PE task `peUnaryTaskDesc target op d t`: the two surfaces `sIn`, `sOut`, the text
    section `text`, and its single decoded task of `nWords` words. -/
structure PeProgramEmitted (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hwx : ByteArray) (info : HwxInfo) (sIn sOut : ValidatedSurface) (text : ByteArray)
    (task : DecodedTask) (nWords : Nat) : Prop where
  /-- `info` is what `validateHwx` returns on `hwx`. -/
  info_valid : validateHwx hwx = .ok info
  info_target : info.target = target
  /-- Exactly two surfaces: input `x`, then output `y`. -/
  surfaces : info.surfaces = #[sIn, sOut]
  input : PeSurface d "x" .input sIn
  output : PeSurface d "y" .output sOut
  no_kernel : info.kernelSection = none
  no_scratch : info.scratchSection = none
  no_relocs : info.relocPatchOffsets = #[]
  /-- BAR slot 6 is the input surface, slot 7 the output surface, slot 4 the zero config slot. -/
  bar_input : resolveBarTarget info 6 = .ok (.surface sIn)
  bar_output : resolveBarTarget info 7 = .ok (.surface sOut)
  bar_config : resolveBarTarget info barSlotConfigZero = .ok .configZero
  /-- `text` is the `__TEXT,__text` section of `hwx`. -/
  text_slice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text
  /-- The text section decodes to exactly one task. -/
  decoded : decodeTaskStream info.target text = .ok #[task]
  task_index : task.taskIndex = 0
  task_start : task.startOffset = 16
  words_ge : 9 ≤ nWords
  words_le : nWords ≤ 0x7ff
  /-- The stream is the 16-byte opening frame followed by the task's `nWords` words. -/
  text_size : text.size = 16 + 4 * nWords
  header : task.header = peTaskHeader target nWords
  /-- Address, value and BAR slot of every decoded write, in stream order. -/
  writes : task.writes.toList.map writeKey = peUnaryWrites target op d t

namespace PeProgramEmitted

variable {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray} {info : HwxInfo}
  {sIn sOut : ValidatedSurface} {text : ByteArray} {task : DecodedTask} {nWords : Nat}

/-- Looking up a decoded write by a predicate on address, value and BAR slot is a lookup in
    `peUnaryWrites`. -/
theorem find? (h : PeProgramEmitted target op d t hwx info sIn sOut text task nWords)
    (p : WriteKey → Bool) :
    (task.writes.find? (fun w => p (writeKey w))).map writeKey = (peUnaryWrites target op d t).find? p := by
  rw [find?_writeKey, h.writes]

/-- No register is written twice by the decoded task. -/
theorem addr_nodup (h : PeProgramEmitted target op d t hwx info sIn sOut text task nWords) :
    (task.writes.map (·.byteAddr)).toList.Nodup := by
  have hN := peUnaryWrites_nodup target op d t
  rw [← h.writes, List.map_map] at hN
  simpa [Function.comp_def, writeKey] using hN

end PeProgramEmitted

theorem array_eq_pair {α : Type} [Inhabited α] (a : Array α) (h : a.size = 2) : a = #[a[0]!, a[1]!] := by
  apply Array.ext
  · simp [h]
  · intro i h1 _
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [getElem!_pos, h]

/-- **What `emitProgram` emits** for the unary PE task: the container round trip and the
    single-task stream round trip applied to `peUnaryTaskDesc`. -/
theorem emitProgram_peUnary_emits (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (sX sY : SurfaceSpec) (e : EmittedProgram)
    (hsX : makeFp16Surface target "x" "input_x" .input d.c d.h d.w = .ok sX)
    (hsY : makeFp16Surface target "y" "output_y" .output d.c d.h d.w = .ok sY)
    (hEmit : emitProgram (peProgramSpec target (peUnaryTaskDesc target op d t) sX sY) = .ok e) :
    ∃ (sIn sOut : ValidatedSurface) (text : ByteArray) (task : DecodedTask) (nWords : Nat),
      PeProgramEmitted target op d t e.hwx e.info sIn sOut text task nWords := by
  obtain ⟨plainRecs, barRecs, nWords, hPack, hn, hn9, hHwx, hInfo⟩ :=
    emitProgram_peUnary_elim target op d t sX sY e hEmit
  obtain ⟨info, hInfo', hProps, ⟨enc, hEnc, hText⟩, hSpans⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain rfl : info = e.info := Except.ok.inj (hInfo'.symm.trans hInfo)
  obtain ⟨hTarget, _, _, hSz, hSurf, _, hReloc, hKern, hScr, hBar4, hBarSurf, _, _⟩ := hProps
  obtain ⟨ws, hn7, hSize, hDec, hKeys⟩ := decodeTaskStream_peTask target nWords _ enc hn hEnc
  have h0 : (0 : Nat) < 2 := by decide
  have h1 : (1 : Nat) < 2 := by decide
  refine ⟨e.info.surfaces[0]!, e.info.surfaces[1]!, enc.bytes, _, nWords,
    { info_valid := hInfo, info_target := hTarget, surfaces := array_eq_pair e.info.surfaces hSz,
      input := peSurface_of_roundTrip target d "x" "input_x" .input sX _ hsX (hSurf 0 h0) (hSpans 0 h0),
      output := peSurface_of_roundTrip target d "y" "output_y" .output sY _ hsY (hSurf 1 h1) (hSpans 1 h1),
      no_kernel := by simpa [programOfSpec, peProgramSpec] using hKern,
      no_scratch := by simpa [programOfSpec, peProgramSpec] using hScr,
      no_relocs := by simpa [programOfSpec] using hReloc,
      bar_input := hBarSurf 0 h0, bar_output := hBarSurf 1 h1, bar_config := hBar4, text_slice := hText,
      decoded := by rw [hTarget]; exact hDec, task_index := rfl, task_start := rfl, words_ge := hn9,
      words_le := hn7, text_size := hSize, header := rfl, writes := ?_ }⟩
  show ws.map writeKey = _
  rw [hKeys]
  exact packTaskRecordsSplit_peUnary_keys target op d t plainRecs barRecs hPack

/-- Everything `compilePe target op d ov = .ok c` determines for a unary op: the tiling `t` and
    its legality, the fields of `c`, the verifier's acceptance, and the emitted program
    (`PeProgramEmitted` of `c.hwx` and `c.info`). -/
structure PeUnaryEmitted (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling)
    (c : CompiledPe) (t : PeTiling) (sIn sOut : ValidatedSurface) (text : ByteArray) (task : DecodedTask)
    (nWords : Nat) : Prop where
  /-- `t` is the override if one was given, else the chooser's result. -/
  tiling_selected : peSelectTiling target d ov = .ok t
  /-- `t` passed `validatePeTiling` (`validatePeTiling_oneSrc_ok_iff` says what that means). -/
  tiling_valid : validatePeTiling target d d none t = .ok ()
  /-- The DMA plane stride fits a 32-bit register. -/
  plane_fits : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat
  c_target : c.target = target
  c_op : c.op = op
  c_outDims : c.outDims = d
  c_tiling : c.tiling = t
  c_direct : c.direct = (computePeL2Layout target d d none t).direct
  c_l2UseBytes : c.l2UseBytes = (computePeL2Layout target d d none t).l2UseBytes
  /-- The verifier accepted the program inside `compilePe`. -/
  verified : ∃ n, verifyHwxTasks c.hwx c.info (requireKnownTask := true) = .ok n
  /-- The container, its surfaces and its single decoded task. -/
  program : PeProgramEmitted target op d t c.hwx c.info sIn sOut text task nWords

/-- **What `compilePe` emits** for `abs` and `square`, for any `tilingOverride`. -/
theorem compilePe_unary_emits (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling)
    (c : CompiledPe) (h : compilePe target op d ov = .ok c) (hop : op = .abs ∨ op = .square) :
    ∃ (t : PeTiling) (sIn sOut : ValidatedSurface) (text : ByteArray) (task : DecodedTask) (nWords : Nat),
      PeUnaryEmitted target op d ov c t sIn sOut text task nWords := by
  rw [compilePe_unary_eq target op d ov hop] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨t, hSel, h⟩ := except_bind_ok_elim h
  obtain ⟨td, hLower, h⟩ := except_bind_ok_elim h
  obtain ⟨sX, hsX, h⟩ := except_bind_ok_elim h
  obtain ⟨sY, hsY, h⟩ := except_bind_ok_elim h
  obtain ⟨e, hEmit, h⟩ := except_bind_ok_elim h
  obtain ⟨nTasks, hVerify, h⟩ := except_bind_ok_elim h
  obtain rfl := Except.ok.inj h
  obtain ⟨hValid, hPlane, rfl⟩ := (lowerPeTask_unary_ok_iff target op d t hop td).mp hLower
  obtain ⟨sIn, sOut, text, task, nWords, hProg⟩ := emitProgram_peUnary_emits target op d t sX sY e hsX hsY hEmit
  exact ⟨t, sIn, sOut, text, task, nWords,
    { tiling_selected := hSel, tiling_valid := hValid, plane_fits := hPlane, c_target := rfl, c_op := rfl,
      c_outDims := rfl, c_tiling := rfl, c_direct := rfl, c_l2UseBytes := rfl, verified := ⟨nTasks, hVerify⟩,
      program := hProg }⟩

end Vane.Proofs.Core
