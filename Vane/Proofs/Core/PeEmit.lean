import Vane.Proofs.Core.Decode
import Vane.Proofs.Core.EmitSingle
import Vane.Proofs.Core.PeWrites
import Vane.Proofs.Core.VerifyPriv

/-!
# What `compilePe` emits, for every `PeOp`

`compilePe_emits` turns a successful `compilePe target op d ov = .ok c` into explicit data
(`PeEmitted`):

* the tiling used and its legality;
* `c.info`: the surfaces `peSurfSpecs op d` in order (inputs, then the output; two for a
  one-source op, three for a binary op), each with the `makeFp16Surface` layout of its shape, no
  kernel, no scratch, no relocations, and the BAR slots `6, 7, ..` that resolve to them;
* the text section of `c.hwx` and its decoding: exactly one task, with header `peTaskHeader`
  and register writes `peWrites target op d t`.

`PeProgramEmitted.oneSrc` and `PeProgramEmitted.twoSrc` name the surfaces for the two shapes of
program. `compilePe_eq` gives `compilePe` as a pipeline for showing that it succeeds.

The proof composes facts that are each established once: `compilePe` as a pipeline
(`compilePe_eq`), the lowered task (`PeLower`), `emitProgram` on one task (`EmitSingle`), the
packed records (`PeWrites`), the container round trip (`Hwx/RoundTrip`) and the single-task
stream round trip (`Decode`). Nothing here depends on the op beyond `peGeom`, `peSurfSpecs` and
`peOpBlock`.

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

/-! ## The surfaces `compilePe` declares -/

/-- One I/O surface of a compiled PE program: its names, direction and logical shape. -/
structure PeSurfSpec where
  short : String
  symbol : String
  dir : SurfaceDirection
  dims : TensorDims

namespace PeSurfSpec

/-- The conditions under which `makeFp16Surface` builds the surface. -/
def Ok (p : PeSurfSpec) : Prop :=
  1 ≤ p.dims.c ∧ 1 ≤ p.dims.h ∧ 1 ≤ p.dims.w ∧ p.dims.c ≤ maxU32Nat ∧ p.dims.h ≤ maxU32Nat ∧
  p.dims.w ≤ maxU32Nat ∧ alignUp (p.dims.c * (p.dims.h * alignUp (2 * p.dims.w) dmaLineBytes)) pageSize ≤ maxU64Nat

/-- The surface `makeFp16Surface` builds. -/
def surface (target : Target) (p : PeSurfSpec) : SurfaceSpec :=
  fp16Surface target p.short p.symbol p.dir p.dims.c p.dims.h p.dims.w

end PeSurfSpec

/-- The surfaces of the program `compilePe` builds, in surface order: `x` and `y` for a
    one-source op, `x`, `z` and `y` for a binary op. The output has the shape `peOutDims op d`. -/
def peSurfSpecs (op : PeOp) (d : TensorDims) : List PeSurfSpec :=
  match op with
  | .binary _ xd zd _ =>
    [⟨"x", "input_x", .input, xd⟩, ⟨"z", "input_z", .input, zd⟩, ⟨"y", "output_y", .output, bcastDims xd zd⟩]
  | _ => [⟨"x", "input_x", .input, d⟩, ⟨"y", "output_y", .output, d⟩]

/-- The surface specs `compilePe` builds. -/
def peMakeSurfaces (target : Target) (op : PeOp) (d : TensorDims) : Except String (Array SurfaceSpec) :=
  (peSurfSpecs op d).mapM (fun p => makeFp16Surface target p.short p.symbol p.dir p.dims.c p.dims.h p.dims.w) >>=
    fun l => pure l.toArray

theorem list_mapM_ok_iff {α β : Type} (f : α → Except String β) (g : α → β) (P : α → Prop)
    (hf : ∀ a b, f a = .ok b ↔ P a ∧ b = g a) (l : List α) (r : List β) :
    l.mapM f = .ok r ↔ (∀ a ∈ l, P a) ∧ r = l.map g := by
  induction l generalizing r with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons a l ih =>
    simp only [List.mapM_cons, except_bind_ok_iff, hf, ih, pure, Except.pure, Except.ok.injEq, List.mem_cons,
      forall_eq_or_imp, List.map_cons]
    constructor
    · rintro ⟨_, ⟨ha, rfl⟩, _, ⟨hl, rfl⟩, rfl⟩
      exact ⟨⟨ha, hl⟩, rfl⟩
    · rintro ⟨⟨ha, hl⟩, rfl⟩
      exact ⟨_, ⟨ha, rfl⟩, _, ⟨hl, rfl⟩, rfl⟩

/-- `peMakeSurfaces` succeeds exactly when every surface is `Ok`, and returns their
    `fp16Surface`s in order. -/
theorem peMakeSurfaces_ok_iff (target : Target) (op : PeOp) (d : TensorDims) (specs : Array SurfaceSpec) :
    peMakeSurfaces target op d = .ok specs ↔
      (∀ p ∈ peSurfSpecs op d, p.Ok) ∧ specs = ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray := by
  have hM := list_mapM_ok_iff
    (fun p : PeSurfSpec => makeFp16Surface target p.short p.symbol p.dir p.dims.c p.dims.h p.dims.w)
    (PeSurfSpec.surface target) PeSurfSpec.Ok
    (fun p b => (makeFp16Surface_ok_iff target p.short p.symbol p.dir p.dims.c p.dims.h p.dims.w b).trans
      (by simp only [PeSurfSpec.Ok, PeSurfSpec.surface, and_assoc]))
    (peSurfSpecs op d)
  unfold peMakeSurfaces
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain rfl := Except.ok.inj h
    obtain ⟨hOk, rfl⟩ := (hM r).mp hr
    exact ⟨hOk, rfl⟩
  · rintro ⟨hOk, rfl⟩
    exact ⟨_, (hM _).mpr ⟨hOk, rfl⟩, rfl⟩

/-! ## `compilePe` as a pipeline -/

/-- The tiling `compilePe` uses: a validated override, or the chooser's result. -/
def peSelectTiling (target : Target) (g : PeGeom) : Option PeTiling → Except String PeTiling
  | some t => do validatePeTiling target g.out g.src1 g.src2Dims t; pure t
  | none => choosePeTiling target g.out g.src1 g.src2Dims

/-- The program `compilePe` hands to `emitProgram`. -/
def peProgramSpec (target : Target) (td : TaskDesc) (surfaces : Array SurfaceSpec) : ProgramSpec :=
  { target := target, surfaces := surfaces, tasks := #[td], kernel := none, scratch := none,
    constants := zeroBytes textConstBytes, ident := some "vane" }

/-- `compilePe` with the geometry resolved to `peGeom` and the surface match reduced to
    `peMakeSurfaces`. -/
theorem compilePe_eq (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling) :
    compilePe target op d ov = (do
      let _ ← resolvePeGeometry op d
      let tiling ← peSelectTiling target (peGeom op d) ov
      let taskDesc ← lowerPeTask target op (peGeom op d).out (peGeom op d).src1 (peGeom op d).src2Dims
        (peGeom op d).bar1 (peGeom op d).src2Bar tiling
      let surfaces ← peMakeSurfaces target op d
      let emitted ← emitProgram (peProgramSpec target taskDesc surfaces)
      let _ ← verifyHwxTasks emitted.hwx emitted.info (requireKnownTask := true)
      pure {
        target := target, op := op, outDims := (peGeom op d).out, tiling := tiling,
        direct := ((peGeom op d).l2 target tiling).direct,
        l2UseBytes := ((peGeom op d).l2 target tiling).l2UseBytes,
        hwx := emitted.hwx, info := emitted.info, sections := emitted.sections }) := by
  unfold compilePe
  cases hR : resolvePeGeometry op d with
  | error e => rfl
  | ok r =>
    obtain ⟨-, rfl⟩ := (resolvePeGeometry_ok_iff op d r).mp hR
    rcases op with _ | _ | _ | ⟨b, xd, zd, rev⟩ <;> rcases ov with _ | t <;>
      simp only [peMakeSurfaces, peSurfSpecs, peSelectTiling, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind,
        hwx_ok_bind] <;>
      rfl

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

/-- A validated surface that agrees with the `fp16Surface` of shape `d` on the round-trip fields
    has the `PeSurface` layout. -/
theorem peSurface_of_roundTrip (target : Target) (d : TensorDims) (name sym : String) (dir : SurfaceDirection)
    (vs : ValidatedSurface) (hOk : (⟨name, sym, dir, d⟩ : PeSurfSpec).Ok)
    (hF : let sp := fp16Surface target name sym dir d.c d.h d.w
      vs.shortName = sp.shortName ∧ vs.symbolName = sp.symbolName ∧ vs.direction = sp.direction ∧
      vs.n = sp.n ∧ vs.channels = sp.channels ∧ vs.height = sp.height ∧ vs.width = sp.width ∧
      vs.rowStride = sp.rowStride ∧ vs.planeStride = sp.planeStride ∧ vs.batchStride = sp.batchStride)
    (hS : let sp := fp16Surface target name sym dir d.c d.h d.w
      vs.span.toNat = sp.n.toNat * sp.batchStride.toNat ∧ vs.span ≤ vs.sect.size) :
    PeSurface d name dir vs := by
  obtain ⟨h1, h2, _, hc, hh, hw, hal⟩ := hOk
  obtain ⟨f1, _, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hF
  dsimp only at h1 h2 hc hh hw hal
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

/-- What a successful `resolveBarTarget` says about the program descriptor: the slot is in range
    and its base address reads back; the zero config slot has base `0`, and a surface slot has a
    non-zero base that the surface lookup resolves to that surface. -/
theorem resolveBarTarget_elim (info : HwxInfo) (slot : UInt8) (tgt : BarTarget)
    (h : resolveBarTarget info slot = .ok tgt) :
    slot.toNat ≤ 63 ∧ ∃ vm, readU64LE info.programDescBytes (16 * (slot.toNat + 1)) = .ok vm ∧
      (tgt = .configZero → vm = 0) ∧
      (∀ s, tgt = .surface s → vm ≠ 0 ∧ info.surfaces.find? (fun x => x.sect.addr == vm) = some s) := by
  unfold resolveBarTarget at h
  obtain ⟨vm, hvm, h⟩ := except_bind_ok_elim h
  rw [vResolveBarSlotVmBase_def] at hvm
  by_cases h63 : slot.toNat > 63
  · simp [h63, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hvm
  simp only [h63, ↓reduceIte] at hvm
  refine ⟨by omega, vm, hvm, ?_⟩
  by_cases hz : vm = 0
  · subst hz
    obtain rfl : BarTarget.configZero = tgt := by simpa [pure, Except.pure] using h
    exact ⟨fun _ => rfl, fun s hs => by cases hs⟩
  · have hz' : (vm == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte] at h
    cases hf : Array.find? (fun s => s.sect.addr == vm) info.surfaces with
    | some surf =>
      rw [hf] at h
      obtain rfl : BarTarget.surface surf = tgt := by simpa [pure, Except.pure] using h
      exact ⟨fun hc => (by cases hc), fun s hs => by cases hs; exact ⟨hz, rfl⟩⟩
    | none =>
      rw [hf] at h
      have hNot : tgt ≠ .configZero ∧ ∀ s, tgt ≠ .surface s := by
        rcases hK : info.kernelSection with _ | k <;> rcases hS : info.scratchSection with _ | sc <;>
          simp only [hK, hS] at h <;> repeat' split at h
        all_goals (cases h; first | done | exact ⟨fun hc => (by cases hc), fun s hs => by cases hs⟩)
      exact ⟨fun hc => absurd hc hNot.1, fun s hs => absurd hs (hNot.2 s)⟩

/-- Surfaces that are each resolved by a BAR slot and have distinct names lie at distinct
    addresses: `resolveBarTarget` finds a surface by its address. -/
theorem surfaces_addr_inj (info : HwxInfo) (n : Nat)
    (hBar : ∀ i, i < n → ∃ slot, resolveBarTarget info slot = .ok (.surface info.surfaces[i]!))
    (hNames : ∀ i j, i < n → j < n → info.surfaces[i]!.shortName = info.surfaces[j]!.shortName → i = j)
    (i j : Nat) (hi : i < n) (hj : j < n) (h : info.surfaces[i]!.sect.addr = info.surfaces[j]!.sect.addr) :
    i = j := by
  obtain ⟨si, hsi⟩ := hBar i hi
  obtain ⟨sj, hsj⟩ := hBar j hj
  obtain ⟨_, vi, _, _, hFi⟩ := resolveBarTarget_elim info si _ hsi
  obtain ⟨_, vj, _, _, hFj⟩ := resolveBarTarget_elim info sj _ hsj
  obtain ⟨_, hFi⟩ := hFi _ rfl
  obtain ⟨_, hFj⟩ := hFj _ rfl
  have hAi : info.surfaces[i]!.sect.addr = vi := by simpa using Array.find?_some hFi
  have hAj : info.surfaces[j]!.sect.addr = vj := by simpa using Array.find?_some hFj
  obtain rfl : vi = vj := hAi.symm.trans (h.trans hAj)
  exact hNames i j hi hj (congrArg ValidatedSurface.shortName (Option.some.inj (hFi.symm.trans hFj)))

/-- The surfaces of a program have distinct names. -/
theorem peSurfSpecs_short_inj (op : PeOp) (d : TensorDims) (i j : Nat) (hi : i < (peSurfSpecs op d).length)
    (hj : j < (peSurfSpecs op d).length) (h : (peSurfSpecs op d)[i].short = (peSurfSpecs op d)[j].short) : i = j := by
  have hN : ((peSurfSpecs op d).map (·.short)).Nodup := by
    cases op <;> simp [peSurfSpecs]
  have hi' : i < ((peSurfSpecs op d).map (·.short)).length := by simpa using hi
  have hj' : j < ((peSurfSpecs op d).map (·.short)).length := by simpa using hj
  rw [List.Nodup, List.pairwise_iff_getElem] at hN
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (by simpa using h) (hN i j hi' hj' hlt)
  · exact heq
  · exact absurd (by simpa using h.symm) (hN j i hj' hi' hgt)

/-- What `emitProgram` did for a PE task: packed its writes into records, encoded the
    `peTaskHeader` for their word count, and emitted and re-validated the container. -/
theorem emitProgram_pe_elim (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling)
    (surfaces : Array SurfaceSpec) (e : EmittedProgram)
    (h : emitProgram (peProgramSpec target (peTaskDesc target op g t) surfaces) = .ok e) :
    ∃ (plainRecs barRecs : Array RegRecord) (nWords : Nat),
      packTaskRecordsSplit (pePlain target op g t) (peBar target g t) = .ok (plainRecs, barRecs) ∧
      nWords = 9 + recordWordsCount (plainRecs ++ barRecs) ∧ 9 ≤ nWords ∧
      emitHwx (programOfSpec (peProgramSpec target (peTaskDesc target op g t) surfaces)
        (singleTaskStream target (peTaskHeader target nWords) (plainRecs ++ barRecs))) = .ok e.hwx ∧
      validateHwx e.hwx = .ok e.info := by
  rw [emitProgram_single_eq _ (peTaskDesc target op g t) 0 rfl rfl rfl rfl] at h
  obtain ⟨⟨plainRecs, barRecs⟩, hPack, h⟩ := except_bind_ok_elim h
  obtain ⟨header, hHdr, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨hwx, hHwx, h⟩ := except_bind_ok_elim h
  obtain ⟨info, hInfo, h⟩ := except_bind_ok_elim h
  obtain ⟨secs, _, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain rfl := Except.ok.inj h
  have hOv : header4Override (peTaskDesc target op g t) = none := by
    simp [header4Override, peTaskDesc]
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

/-- What the container `hwx` with validated summary `info` holds when it was emitted for the PE
    task of `op` on `d` at tiling `t`: the surfaces `peSurfSpecs op d`, the text section `text`,
    and its single decoded task of `nWords` words. -/
structure PeProgramEmitted (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hwx : ByteArray) (info : HwxInfo) (text : ByteArray) (task : DecodedTask) (nWords : Nat) : Prop where
  /-- `info` is what `validateHwx` returns on `hwx`. -/
  info_valid : validateHwx hwx = .ok info
  info_target : info.target = target
  /-- One surface per entry of `peSurfSpecs op d`, in that order. -/
  surf_count : info.surfaces.size = (peSurfSpecs op d).length
  /-- Surface `i` has the name, direction and `makeFp16Surface` layout of spec `i`. -/
  surf_layout : ∀ i (h : i < (peSurfSpecs op d).length),
    PeSurface (peSurfSpecs op d)[i].dims (peSurfSpecs op d)[i].short (peSurfSpecs op d)[i].dir info.surfaces[i]!
  /-- BAR slot `6 + i` is surface `i`. -/
  surf_bar : ∀ i, i < (peSurfSpecs op d).length →
    resolveBarTarget info (6 + i.toUInt8) = .ok (.surface info.surfaces[i]!)
  no_kernel : info.kernelSection = none
  no_scratch : info.scratchSection = none
  no_relocs : info.relocPatchOffsets = #[]
  /-- BAR slot 4 is the zero config slot. -/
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
  writes : task.writes.toList.map writeKey = peWrites target op d t

/-- The surfaces of a one-source program: input `x` on BAR slot 6, output `y` on BAR slot 7,
    both of shape `d`. -/
structure PeOneSrcSurfaces (d : TensorDims) (info : HwxInfo) (sIn sOut : ValidatedSurface) : Prop where
  surfaces : info.surfaces = #[sIn, sOut]
  input : PeSurface d "x" .input sIn
  output : PeSurface d "y" .output sOut
  bar_input : resolveBarTarget info 6 = .ok (.surface sIn)
  bar_output : resolveBarTarget info 7 = .ok (.surface sOut)

/-- The surfaces of a two-source program: inputs `x : xd` (BAR slot 6) and `z : zd` (BAR
    slot 7), output `y` of the broadcast shape (BAR slot 8). -/
structure PeTwoSrcSurfaces (xd zd : TensorDims) (info : HwxInfo) (sX sZ sOut : ValidatedSurface) : Prop where
  surfaces : info.surfaces = #[sX, sZ, sOut]
  x : PeSurface xd "x" .input sX
  z : PeSurface zd "z" .input sZ
  output : PeSurface (bcastDims xd zd) "y" .output sOut
  bar_x : resolveBarTarget info 6 = .ok (.surface sX)
  bar_z : resolveBarTarget info 7 = .ok (.surface sZ)
  bar_output : resolveBarTarget info 8 = .ok (.surface sOut)
  /-- The two inputs are told apart by their section address. -/
  addr_ne : sX.sect.addr ≠ sZ.sect.addr

theorem array_eq_pair {α : Type} [Inhabited α] (a : Array α) (h : a.size = 2) : a = #[a[0]!, a[1]!] := by
  apply Array.ext
  · simp [h]
  · intro i h1 _
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [getElem!_pos, h]

theorem array_eq_triple {α : Type} [Inhabited α] (a : Array α) (h : a.size = 3) : a = #[a[0]!, a[1]!, a[2]!] := by
  apply Array.ext
  · simp [h]
  · intro i h1 _
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [getElem!_pos, h]

namespace PeProgramEmitted

variable {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray} {info : HwxInfo}
  {text : ByteArray} {task : DecodedTask} {nWords : Nat}

/-- Looking up a decoded write by a predicate on address, value and BAR slot is a lookup in
    `peWrites`. -/
theorem find? (h : PeProgramEmitted target op d t hwx info text task nWords) (p : WriteKey → Bool) :
    (task.writes.find? (fun w => p (writeKey w))).map writeKey = (peWrites target op d t).find? p := by
  rw [find?_writeKey, h.writes]

/-- No register is written twice by the decoded task. -/
theorem addr_nodup (h : PeProgramEmitted target op d t hwx info text task nWords) :
    (task.writes.map (·.byteAddr)).toList.Nodup := by
  have hN := peWrites_nodup target op d t
  rw [← h.writes, List.map_map] at hN
  simpa [Function.comp_def, writeKey] using hN

/-- Distinct surfaces lie at distinct addresses, so a surface is identified by its section
    address (as `Machine.inputFor` and the verifier look it up). -/
theorem surf_addr_inj (h : PeProgramEmitted target op d t hwx info text task nWords) (i j : Nat)
    (hi : i < (peSurfSpecs op d).length) (hj : j < (peSurfSpecs op d).length)
    (hA : info.surfaces[i]!.sect.addr = info.surfaces[j]!.sect.addr) : i = j :=
  surfaces_addr_inj info _ (fun i hi => ⟨_, h.surf_bar i hi⟩)
    (fun i j hi hj hN => peSurfSpecs_short_inj op d i j hi hj
      (((h.surf_layout i hi).shortName.symm.trans hN).trans (h.surf_layout j hj).shortName)) i j hi hj hA

/-- The two surfaces of a one-source program (`abs`, `square`, chain). -/
theorem oneSrc (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op.isTwoSource = false) :
    PeOneSrcSurfaces d info info.surfaces[0]! info.surfaces[1]! := by
  have hS : peSurfSpecs op d = [⟨"x", "input_x", .input, d⟩, ⟨"y", "output_y", .output, d⟩] := by
    cases op <;> first | rfl | cases hop
  have hc := h.surf_count
  have hl := h.surf_layout
  have hb := h.surf_bar
  rw [hS] at hc hl hb
  exact ⟨array_eq_pair _ hc, hl 0 (by simp), hl 1 (by simp), hb 0 (by simp), hb 1 (by simp)⟩

end PeProgramEmitted

/-- The three surfaces of a two-source program. -/
theorem PeProgramEmitted.twoSrc {target : Target} {b : PeBinOp} {xd zd d : TensorDims} {rev : Bool} {t : PeTiling}
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target (.binary b xd zd rev) d t hwx info text task nWords) :
    PeTwoSrcSurfaces xd zd info info.surfaces[0]! info.surfaces[1]! info.surfaces[2]! :=
  ⟨array_eq_triple _ h.surf_count, h.surf_layout 0 (by simp [peSurfSpecs]), h.surf_layout 1 (by simp [peSurfSpecs]),
    h.surf_layout 2 (by simp [peSurfSpecs]), h.surf_bar 0 (by simp [peSurfSpecs]), h.surf_bar 1 (by simp [peSurfSpecs]),
    h.surf_bar 2 (by simp [peSurfSpecs]),
    fun hA => absurd (h.surf_addr_inj 0 1 (by simp [peSurfSpecs]) (by simp [peSurfSpecs]) hA) (by decide)⟩

/-- **What `emitProgram` emits** for the PE task of `op` on `d`: the container round trip and the
    single-task stream round trip applied to `peTaskDesc`. -/
theorem emitProgram_pe_emits (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (specs : Array SurfaceSpec) (e : EmittedProgram)
    (hSpecs : peMakeSurfaces target op d = .ok specs)
    (hEmit : emitProgram (peProgramSpec target (peTaskDesc target op (peGeom op d) t) specs) = .ok e) :
    ∃ (text : ByteArray) (task : DecodedTask) (nWords : Nat),
      PeProgramEmitted target op d t e.hwx e.info text task nWords := by
  obtain ⟨hOk, rfl⟩ := (peMakeSurfaces_ok_iff target op d specs).mp hSpecs
  obtain ⟨plainRecs, barRecs, nWords, hPack, hn, hn9, hHwx, hInfo⟩ :=
    emitProgram_pe_elim target op (peGeom op d) t _ e hEmit
  obtain ⟨info, hInfo', hProps, ⟨enc, hEnc, hText⟩, hSpans⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain rfl : info = e.info := Except.ok.inj (hInfo'.symm.trans hInfo)
  obtain ⟨hTarget, _, _, hSz, hSurf, _, hReloc, hKern, hScr, hBar4, hBarSurf, _, _⟩ := hProps
  obtain ⟨ws, hn7, hSize, hDec, hKeys⟩ := decodeTaskStream_peTask target nWords _ enc hn hEnc
  have hLen : ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray.size = (peSurfSpecs op d).length := by
    simp
  have hProgSurf : ∀ i (h : i < (peSurfSpecs op d).length),
      (programOfSpec (peProgramSpec target (peTaskDesc target op (peGeom op d) t)
        ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray)
        (singleTaskStream target (peTaskHeader target nWords) (plainRecs ++ barRecs))).surfaces[i]! =
      fp16Surface target (peSurfSpecs op d)[i].short (peSurfSpecs op d)[i].symbol (peSurfSpecs op d)[i].dir
        (peSurfSpecs op d)[i].dims.c (peSurfSpecs op d)[i].dims.h (peSurfSpecs op d)[i].dims.w := by
    intro i h
    simp [programOfSpec, peProgramSpec, h, PeSurfSpec.surface]
  refine ⟨enc.bytes, _, nWords,
    { info_valid := hInfo, info_target := hTarget, surf_count := hSz.trans hLen,
      surf_layout := fun i h => peSurface_of_roundTrip target _ _ _ _ _ (hOk _ (List.getElem_mem h))
        (hProgSurf i h ▸ hSurf i (hLen ▸ h)) (hProgSurf i h ▸ hSpans i (hLen ▸ h)),
      surf_bar := fun i h => hBarSurf i (hLen ▸ h),
      no_kernel := by simpa [programOfSpec, peProgramSpec] using hKern,
      no_scratch := by simpa [programOfSpec, peProgramSpec] using hScr,
      no_relocs := by simpa [programOfSpec] using hReloc,
      bar_config := hBar4, text_slice := hText,
      decoded := by rw [hTarget]; exact hDec, task_index := rfl, task_start := rfl, words_ge := hn9,
      words_le := hn7, text_size := hSize, header := rfl, writes := ?_ }⟩
  show ws.map writeKey = _
  rw [hKeys]
  exact packTaskRecordsSplit_pe_keys target op (peGeom op d) t plainRecs barRecs hPack

/-- Everything `compilePe target op d ov = .ok c` determines: the tiling `t` and its legality,
    the fields of `c`, the verifier's acceptance, and the emitted program (`PeProgramEmitted` of
    `c.hwx` and `c.info`). -/
structure PeEmitted (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling)
    (c : CompiledPe) (t : PeTiling) (text : ByteArray) (task : DecodedTask) (nWords : Nat) : Prop where
  /-- The shapes passed `resolvePeGeometry`. -/
  geom_ok : PeGeomOk op d
  /-- `t` is the override if one was given, else the chooser's result. -/
  tiling_selected : peSelectTiling target (peGeom op d) ov = .ok t
  /-- `t` passed `validatePeTiling` (`validatePeTiling_ok_iff` says what that means). -/
  tiling_valid : (peGeom op d).Valid target t
  /-- The output DMA plane stride fits a 32-bit register. -/
  plane_fits : (peGeom op d).PlaneFits
  /-- `makeFp16Surface` accepted every surface. -/
  surfaces_ok : ∀ p ∈ peSurfSpecs op d, p.Ok
  c_target : c.target = target
  c_op : c.op = op
  c_outDims : c.outDims = peOutDims op d
  c_tiling : c.tiling = t
  c_direct : c.direct = ((peGeom op d).l2 target t).direct
  c_l2UseBytes : c.l2UseBytes = ((peGeom op d).l2 target t).l2UseBytes
  /-- The verifier accepted the program inside `compilePe`. -/
  verified : ∃ n, verifyHwxTasks c.hwx c.info (requireKnownTask := true) = .ok n
  /-- The container, its surfaces and its single decoded task. -/
  program : PeProgramEmitted target op d t c.hwx c.info text task nWords

/-- **What `compilePe` emits**, for every `PeOp` and any `tilingOverride`. -/
theorem compilePe_emits (target : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling)
    (c : CompiledPe) (h : compilePe target op d ov = .ok c) :
    ∃ (t : PeTiling) (text : ByteArray) (task : DecodedTask) (nWords : Nat),
      PeEmitted target op d ov c t text task nWords := by
  rw [compilePe_eq target op d ov] at h
  obtain ⟨r, hGeom, h⟩ := except_bind_ok_elim h
  obtain ⟨t, hSel, h⟩ := except_bind_ok_elim h
  obtain ⟨td, hLower, h⟩ := except_bind_ok_elim h
  obtain ⟨specs, hSpecs, h⟩ := except_bind_ok_elim h
  obtain ⟨e, hEmit, h⟩ := except_bind_ok_elim h
  obtain ⟨nTasks, hVerify, h⟩ := except_bind_ok_elim h
  obtain rfl := Except.ok.inj h
  obtain ⟨hValid, hPlane, rfl⟩ := (lowerPeTask_ok_iff target op (peGeom op d) t td).mp hLower
  obtain ⟨text, task, nWords, hProg⟩ := emitProgram_pe_emits target op d t specs e hSpecs hEmit
  exact ⟨t, text, task, nWords,
    { geom_ok := ((resolvePeGeometry_ok_iff op d r).mp hGeom).1, tiling_selected := hSel, tiling_valid := hValid,
      plane_fits := hPlane, surfaces_ok := ((peMakeSurfaces_ok_iff target op d specs).mp hSpecs).1,
      c_target := rfl, c_op := rfl, c_outDims := peGeom_out op d, c_tiling := rfl, c_direct := rfl,
      c_l2UseBytes := rfl, verified := ⟨nTasks, hVerify⟩, program := hProg }⟩

end Vane.Proofs.Core
