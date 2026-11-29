import Vane.Proofs.Core.MachineRun
import Vane.Proofs.Core.MachineF16

/-!
# The emitted PE task in the machine model

Connects P1's `PeProgramEmitted` to the hypotheses of `MachineRun`, for every `PeOp`: every
lookup the model performs is a membership in the explicit list `peWrites`, each base pair
resolves to the surface of its BAR slot, and each port is `surfPort` of that surface's shape.

Everything up to the op is stated on the task geometry `peGeom op d` and proved once
(`taskDecoded`, `taskRegs`, `src1Port`, `src2Port`, `resPort`). The op enters in two places only:

* a one-source op through its register set `peOneSrcRegs` and element function `peOneSrcFn`
  (`run_oneSrcBody`): `abs` and `square` by their `peOp` word, a chain by its constants;
* a two-source op through its `peOp` word (`run_twoSrc`), which is stated on the hardware sources,
  so `rev` is an instance.

Direct and staged tilings differ in the direct flag of `PeTaskRegs`, which the model does not read.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.HwxRoundTrip

/-! ## The op in the model -/

/-- The register set the model checks a one-source op against. -/
def peOneSrcRegs : PeOp → List Nat
  | .chain _ _ _ => chainRegs
  | _ => knownRegs

/-- What the model computes on one element for a one-source op. -/
def peOneSrcFn {α : Type} [PeScalar α] : PeOp → α → α
  | .square => UnaryOp.square.apply
  | .chain inScale bias scale => peChainSem inScale bias scale
  | _ => UnaryOp.abs.apply

/-- The model's chain on the widened constants is the chain of the op. -/
theorem chainApply_widened {α : Type} [PeScalar α] (inScale bias scale : Option UInt16) :
    chainApply (α := α) ((inScale.map f16ToF32Bits).map PeScalar.const) ((bias.map f16ToF32Bits).map PeScalar.const)
      ((scale.map f16ToF32Bits).map PeScalar.const) = peChainSem inScale bias scale := by
  funext v
  cases inScale <;> cases bias <;> cases scale <;> rfl

/-- A chain with a constant has a constant in the model's reading. -/
theorem chain_has_const {β γ : Type} (inScale bias scale : Option UInt16) (f : UInt16 → β) (g : β → γ)
    (h : inScale.isSome = true ∨ bias.isSome = true ∨ scale.isSome = true) :
    (((inScale.map f).map g).isNone && ((bias.map f).map g).isNone && ((scale.map f).map g).isNone) = false := by
  cases inScale <;> cases bias <;> cases scale <;> simp at h ⊢

/-- The modelled op a binary `PeBinOp` lowers to. -/
def peBinaryOp : PeBinOp → BinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .max => .max
  | .min => .min

theorem peOpBlock_binary (b : PeBinOp) (xd zd : TensorDims) (rev : Bool) :
    peOpBlock (.binary b xd zd rev) = [{ byteAddr := regPeOp, value := binaryOpWord (peBinaryOp b) }] := by
  cases b <;> rfl

/-- The model's two-source op on the hardware sources is the op on `x` and `z`: without `rev`
    hardware source 1 is `x`, with `rev` it is `z`. -/
theorem peBinaryOp_apply {α : Type} [PeScalar α] (b : PeBinOp) (x z : α) :
    (peBinaryOp b).apply x z = peBinarySem b false x z ∧ (peBinaryOp b).apply z x = peBinarySem b true x z := by
  cases b <;> exact ⟨rfl, rfl⟩

/-! ## Register sets -/

/-- The addresses of a task lie in a register set that holds the shared registers of its source
    count and the addresses of its arithmetic block. -/
theorem peTaskWrites_known (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (regs : List Nat)
    (hBase : ∀ a ∈ (if g.twoSrc then binaryRegs else knownRegs), a ∈ regs)
    (hOp : ∀ a ∈ peOpAddrs op, a ∈ regs) : ∀ a ∈ (peTaskWrites target op g t).map (·.1), a ∈ regs := by
  have hShared : ∀ two direct, ∀ a ∈ peLowAddrs two direct ++ peHighAddrs two ++ peBarAddrs two,
      a ∈ (if two then binaryRegs else knownRegs) := by decide
  intro a ha
  rw [peTaskWrites_addrs] at ha
  simp only [List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact hBase a (hShared _ _ a (List.mem_append_left _ (List.mem_append_left _ ha)))
  · exact hOp a ha
  · exact hBase a (hShared _ true a (List.mem_append_left _ (List.mem_append_right _ ha)))
  · exact hBase a (hShared _ true a (List.mem_append_right _ ha))

/-- The registers of the arithmetic block are written by that block only. -/
theorem peArith_not_shared : ∀ two direct, ∀ a ∈ [regPeOp, regPeBias, regPeScale, regPeInScale],
    a ∉ peLowAddrs two direct ++ peHighAddrs two ++ peBarAddrs two := by decide

/-- The addresses of a chain's arithmetic block, by which constants it has. -/
def chainAddrs (inScale bias scale : Bool) : List Nat :=
  (if bias then [regPeBias] else []) ++ (if scale then [regPeScale] else []) ++
    (if inScale then [regPeInScale] else [])

theorem peOpAddrs_chain (inScale bias scale : Option UInt16) :
    peOpAddrs (.chain inScale bias scale) = chainAddrs inScale.isSome bias.isSome scale.isSome := by
  cases inScale <;> cases bias <;> cases scale <;> rfl

/-- A chain writes chain registers only, no `peOp`, and no register of a constant it lacks. -/
theorem chainAddrs_spec : ∀ i b s, (∀ a ∈ chainAddrs i b s, a ∈ chainRegs) ∧ regPeOp ∉ chainAddrs i b s ∧
    (i = false → regPeInScale ∉ chainAddrs i b s) ∧ (b = false → regPeBias ∉ chainAddrs i b s) ∧
    (s = false → regPeScale ∉ chainAddrs i b s) := by decide

/-- Every register of a one-source task is in the register set of its op. -/
theorem peWrites_oneSrc_known (target : Target) {op : PeOp} (d : TensorDims) (t : PeTiling)
    (hop : op.isTwoSource = false) : ∀ a ∈ (peWrites target op d t).map (·.1), a ∈ peOneSrcRegs op := by
  have hChain : ∀ a ∈ knownRegs, a ∈ chainRegs := by decide
  rw [peWrites_oneSrc target d t hop]
  refine peTaskWrites_known target op _ t _ ?_ ?_
  · rcases op with _ | _ | _ | _ <;> first | exact fun a ha => ha | exact hChain | cases hop
  · rcases op with _ | _ | ⟨i, b, s⟩ | _
    case chain => rw [peOpAddrs_chain]; exact (chainAddrs_spec _ _ _).1
    case binary => cases hop
    all_goals decide

/-! ## Reading the output -/

/-- One element of the output of a two-source run is the op of the broadcast reads of the two
    hardware source tensors. -/
theorem elem_twoSrcOut {α : Type} (o s1 s2 : TensorDims) (t1 : Tensor α s1) (t2 : Tensor α s2)
    (h1 : BcastInto s1 o) (h2 : BcastInto s2 o) (f : α → α → α) (ch : Fin o.c) (r : Fin o.h) (col : Fin o.w) :
    elem o (portTable (surfPort o) o.c o.h o.w (surfSpan o / 2) fun ch y x =>
      (elem s1 (surfaceOf s1 t1) (bcastIdx s1.c ch) (bcastIdx s1.h y) (bcastIdx s1.w x)).bind fun a =>
        (elem s2 (surfaceOf s2 t2) (bcastIdx s2.c ch) (bcastIdx s2.h y) (bcastIdx s2.w x)).map fun b => f a b)
      ch r col = (t1.bget ch r col).bind fun a => (t2.bget ch r col).map fun b => f a b := by
  obtain ⟨a1, a2, a3⟩ := h1.idx ch.isLt r.isLt col.isLt
  obtain ⟨c1, c2, c3⟩ := h2.idx ch.isLt r.isLt col.isLt
  rw [elem_portTable, elem_surfaceOf_bget s1 t1 a1 a2 a3, elem_surfaceOf_bget s2 t2 c1 c2 c3]

/-- One element of the output of a one-source run is the element function of the tensor's
    element. -/
theorem elem_oneSrcOut {α : Type} (d : TensorDims) (x : Tensor α d) (f : α → α) (ch : Fin d.c) (r : Fin d.h)
    (col : Fin d.w) :
    elem d (portTable (surfPort d) d.c d.h d.w (surfSpan d / 2) fun ch y col =>
      (elem d (surfaceOf d x) ch y col).map f) ch r col = (x.bget ch r col).map f := by
  rw [elem_portTable, elem_surfaceOf_bget_of_lt d x ch.isLt r.isLt col.isLt]

namespace PeProgramEmitted

variable {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray} {info : HwxInfo}
  {text : ByteArray} {task : DecodedTask} {nWords : Nat}

/-! ## Lookups in `peWrites` -/

/-- A member of `peWrites` is what the lookup of its address finds. -/
theorem writes_of_mem (h : PeProgramEmitted target op d t hwx info text task nWords)
    {a : Nat} {v : UInt32} {s : Option UInt8} (hk : (a, v, s) ∈ peWrites target op d t) :
    Writes task.writes a v s := by
  have hf := h.find? (fun k => k.1 == a)
  rw [find?_addr_of_mem (peWrites_nodup target op d t) hk] at hf
  obtain ⟨w, hw, hkey⟩ := Option.map_eq_some_iff.mp hf
  simp only [writeKey, Prod.mk.injEq] at hkey
  exact ⟨w, hw, hkey.2.1, hkey.2.2⟩

/-- No decoded write satisfies a predicate that no member of `peWrites` satisfies. -/
theorem find?_none (h : PeProgramEmitted target op d t hwx info text task nWords) (p : WriteKey → Bool)
    (hp : ∀ k ∈ peWrites target op d t, p k = false) : task.writes.find? (fun w => p (writeKey w)) = none := by
  have hf := h.find? p
  rw [List.find?_eq_none.mpr fun k hk => by simp [hp k hk]] at hf
  exact Option.map_eq_none_iff.mp hf

/-- Every register the task writes is in a register set that holds every address of `peWrites`. -/
theorem known (h : PeProgramEmitted target op d t hwx info text task nWords) (regs : List Nat)
    (hK : ∀ a ∈ (peWrites target op d t).map (·.1), a ∈ regs) :
    task.writes.find? (fun w => !regs.contains w.byteAddr) = none :=
  h.find?_none (fun k => !regs.contains k.1) fun k hk => by
    simpa using hK k.1 (List.mem_map_of_mem hk)

/-- A register of the arithmetic block that the op does not write is not written. -/
theorem arith_not_written (h : PeProgramEmitted target op d t hwx info text task nWords) {a : Nat}
    (ha : a ∈ [regPeOp, regPeBias, regPeScale, regPeInScale]) (hOp : a ∉ peOpAddrs op) :
    task.writes.find? (fun w => w.byteAddr == a) = none := by
  refine h.find?_none (fun k => k.1 == a) fun k hk => ?_
  have hm := List.mem_map_of_mem (f := (·.1)) hk
  rw [peWrites, peTaskWrites_addrs] at hm
  have hS := peArith_not_shared (peGeom op d).twoSrc ((peGeom op d).l2 target t).direct a ha
  simp only [List.mem_append, not_or] at hm hS
  rw [beq_eq_false_iff_ne]
  rintro rfl
  rcases hm with ((hm | hm) | hm) | hm
  · exact hS.1.1 hm
  · exact hOp hm
  · exact hS.1.2 hm
  · exact hS.2 hm

/-- Proves a membership in the writes of a task by looking in the named block. -/
local macro "pe_mem" blk:ident : tactic =>
  `(tactic| simp [peWrites, mem_peTaskWrites, $blk:ident, plainKey])

/-! ## The task, whatever the op -/

/-- The program holds one PE elementwise task, in the mode of its source count. -/
theorem taskDecoded (h : PeProgramEmitted target op d t hwx info text task nWords) :
    PeTaskDecoded hwx info task (peGeom op d).twoSrc where
  text := ⟨text, h.text_slice, h.decoded⟩
  nodup := h.addr_nodup
  kind := classifyTask_peOp task (peGeom op d).twoSrc
    (h.writes_of_mem (s := none)
      (v := t.k.toUInt32 ||| (peTileM (peGeom op d).twoSrc t.k t.tileHeight).toUInt32 <<< 4) (by pe_mem peDimsBlock))
    (h.writes_of_mem (s := none) (by pe_mem peDimsBlock))
  peCommon := h.writes_of_mem (by pe_mem peDimsBlock)

/-- The dimension block and the port configuration of the decoded task, in the model's reading:
    the output shape of the task, on every op. -/
theorem taskRegs (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hd : DimsInRange (peGeom op d).out) :
    PeTaskRegs task.writes (peGeom op d).out.c (peGeom op d).out.h (peGeom op d).out.w (peGeom op d).twoSrc
      ((peGeom op d).l2 target t).direct where
  nodup := h.addr_nodup
  c_pos := hd.1
  c_le := by have := hd.2.1; unfold maxU32Nat; omega
  h_pos := hd.2.2.1
  h_le := hd.2.2.2.1
  w_pos := hd.2.2.2.2.1
  w_le := hd.2.2.2.2.2
  peCommon := h.writes_of_mem (by pe_mem peDimsBlock)
  win := h.writes_of_mem (by pe_mem peDimsBlock)
  hin := h.writes_of_mem (by pe_mem peDimsBlock)
  cin := h.writes_of_mem (by pe_mem peDimsBlock)
  wout := h.writes_of_mem (by pe_mem peDimsBlock)
  hout := h.writes_of_mem (by pe_mem peDimsBlock)
  cout := h.writes_of_mem (by pe_mem peDimsBlock)
  batch := h.writes_of_mem (by pe_mem peDimsBlock)
  src1Cfg := h.writes_of_mem (by pe_mem peSrcCfgBlock)
  src2Cfg := h.writes_of_mem (by pe_mem peSrcCfgBlock)
  resCfg := h.writes_of_mem (by pe_mem peResL2Block)
  src1Fmt := h.writes_of_mem (by pe_mem peDmaFmt)
  resFmt := h.writes_of_mem (by pe_mem peResDmaBlock)

/-! ## Ports -/

/-- A base pair tagged with a slot that resolves to a surface of the compiler's layout decodes
    to that surface and `surfPort s`. Every DMA port of a task is an instance. -/
theorem decodePort_surfPort (h : PeProgramEmitted target op d t hwx info text task nWords) (s : TensorDims)
    (hh : 1 ≤ s.h) (hplane : surfPlane s ≤ maxU32Nat) (lo hi rowA planeA : Nat) (slot : UInt8) (name : String)
    (dir : SurfaceDirection) (vs : ValidatedSurface) (label : String)
    (hLo : (lo, 0, some slot) ∈ peWrites target op d t) (hHi : (hi, 0, some slot) ∈ peWrites target op d t)
    (hRow : (rowA, (surfRow s).toUInt32, none) ∈ peWrites target op d t)
    (hPlane : (planeA, (surfPlane s).toUInt32, none) ∈ peWrites target op d t)
    (hBar : resolveBarTarget info slot = .ok (.surface vs)) (hS : PeSurface s name dir vs) :
    decodePort info task.writes lo hi rowA planeA dir label = .ok (vs, surfPort s) := by
  have hrow : surfRow s ≤ maxU32Nat := Nat.le_trans (Nat.le_mul_of_pos_left _ hh) hplane
  rw [decodePort_ok info task.writes lo hi rowA planeA dir label slot vs (h.writes_of_mem hLo) (h.writes_of_mem hHi)
    hBar hS.direction (h.writes_of_mem hRow) (h.writes_of_mem hPlane)]
  simp [surfPort, u32_toNat_of_le _ hrow, u32_toNat_of_le _ hplane]

/-- The port of hardware source 1. -/
theorem src1Port (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hh : 1 ≤ (peGeom op d).src1.h) (hplane : surfPlane (peGeom op d).src1 ≤ maxU32Nat) (name : String)
    (vs : ValidatedSurface) (label : String)
    (hBar : resolveBarTarget info (peGeom op d).bar1 = .ok (.surface vs))
    (hS : PeSurface (peGeom op d).src1 name .input vs) :
    decodePort info task.writes regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride .input label =
      .ok (vs, surfPort (peGeom op d).src1) :=
  h.decodePort_surfPort _ hh hplane _ _ _ _ _ name _ vs label (by pe_mem peBarKeys) (by pe_mem peBarKeys)
    (by simp [peWrites, mem_peTaskWrites, peDmaStrides, plainKey, surfRow])
    (by simp [peWrites, mem_peTaskWrites, peDmaStrides, plainKey, surfPlane, surfRow]) hBar hS

/-- The port of hardware source 2 of a two-source task. -/
theorem src2Port (h : PeProgramEmitted target op d t hwx info text task nWords) {s2 : TensorDims} {b2 : UInt8}
    (hg : (peGeom op d).src2 = some (s2, b2)) (hh : 1 ≤ s2.h) (hplane : surfPlane s2 ≤ maxU32Nat) (name : String)
    (vs : ValidatedSurface) (label : String) (hBar : resolveBarTarget info b2 = .ok (.surface vs))
    (hS : PeSurface s2 name .input vs) :
    decodePort info task.writes regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride .input label =
      .ok (vs, surfPort s2) :=
  h.decodePort_surfPort _ hh hplane _ _ _ _ _ name _ vs label (by simp [peWrites, mem_peTaskWrites, peBarKeys, hg])
    (by simp [peWrites, mem_peTaskWrites, peBarKeys, hg])
    (by simp [peWrites, mem_peTaskWrites, PeGeom.src2Part, hg, peDmaStrides, plainKey, surfRow])
    (by simp [peWrites, mem_peTaskWrites, PeGeom.src2Part, hg, peDmaStrides, plainKey, surfPlane, surfRow]) hBar hS

/-- The result port. -/
theorem resPort (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hh : 1 ≤ (peGeom op d).out.h) (hplane : surfPlane (peGeom op d).out ≤ maxU32Nat) (name : String)
    (vs : ValidatedSurface) (label : String)
    (hBar : resolveBarTarget info (peGeom op d).resBar = .ok (.surface vs))
    (hS : PeSurface (peGeom op d).out name .output vs) :
    decodePort info task.writes regResBaseLo regResBaseHi regResDmaRowStride regResDmaPlaneStride .output label =
      .ok (vs, surfPort (peGeom op d).out) :=
  h.decodePort_surfPort _ hh hplane _ _ _ _ _ name _ vs label (by pe_mem peBarKeys) (by pe_mem peBarKeys)
    (by simp [peWrites, mem_peTaskWrites, peResDmaBlock, peDmaStrides, plainKey, surfRow])
    (by simp [peWrites, mem_peTaskWrites, peResDmaBlock, peDmaStrides, plainKey, surfPlane, surfRow]) hBar hS

/-! ## One-source ops -/

/-- A chain constant register in the model's reading: absent, or the widened constant. -/
theorem chainConst {α : Type} [PeScalar α] (h : PeProgramEmitted target op d t hwx info text task nWords)
    (c? : Option UInt16) {a : Nat} (name : String) (ha : a ∈ [regPeOp, regPeBias, regPeScale, regPeInScale])
    (hIn : ∀ c, c? = some c → (a, f16ToF32Bits c, none) ∈ peWrites target op d t)
    (hOut : c? = none → a ∉ peOpAddrs op) :
    Machine.chainConst (α := α) task.writes a name = .ok ((c?.map f16ToF32Bits).map PeScalar.const) := by
  refine chainConst_ok _ _ _ _ ?_
  rcases c? with _ | c
  · exact h.arith_not_written ha (hOut rfl)
  · exact ⟨⟨_, h.writes_of_mem (hIn c rfl)⟩, isWidenedF16_f16ToF32Bits c⟩

/-- A one-source task whose arithmetic block is the `peOp` word of a unary op runs `runOneSrc`
    on the unary register set. -/
theorem run_unaryBody {α : Type} [PeScalar α] (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hD : PeTaskDecoded hwx info task false) (uop : UnaryOp)
    (hBlk : peOpBlock op = [{ byteAddr := regPeOp, value := unaryOpWord uop }]) (inputs : Array (Surface α)) :
    run hwx info inputs = runOneSrc info task.writes inputs knownRegs uop.apply :=
  hD.run_unary uop (h.writes_of_mem (s := none) (by simp [peWrites, mem_peTaskWrites, hBlk, plainKey])) inputs

/-- **The body a one-source program runs**: `runOneSrc` with the register set and the element
    function of the op. -/
theorem run_oneSrcBody {α : Type} [PeScalar α] (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hop : op.isTwoSource = false) (hG : PeGeomOk op d) (inputs : Array (Surface α)) :
    run hwx info inputs = runOneSrc info task.writes inputs (peOneSrcRegs op) (peOneSrcFn op) := by
  have hD := h.taskDecoded
  rw [peGeom_oneSrc d hop] at hD
  rcases op with _ | _ | ⟨i, b, s⟩ | _
  case chain =>
    obtain ⟨-, hNoOp, hNoI, hNoB, hNoS⟩ := chainAddrs_spec i.isSome b.isSome s.isSome
    rw [← peOpAddrs_chain] at hNoOp hNoI hNoB hNoS
    rw [hD.run_chain (h.arith_not_written (by simp) hNoOp) _ _ _
      (h.chainConst i "peInScale" (by simp) (fun c hc => by subst hc; pe_mem peOpBlock) (fun hc => hNoI (by rw [hc]; rfl)))
      (h.chainConst b "peBias" (by simp) (fun c hc => by subst hc; pe_mem peOpBlock) (fun hc => hNoB (by rw [hc]; rfl)))
      (h.chainConst s "peScale" (by simp) (fun c hc => by subst hc; pe_mem peOpBlock) (fun hc => hNoS (by rw [hc]; rfl)))
      (chain_has_const i b s _ _ hG.2), chainApply_widened]
    rfl
  case binary => cases hop
  case abs => exact h.run_unaryBody hD .abs rfl inputs
  case square => exact h.run_unaryBody hD .square rfl inputs

/-- **The run of a one-source program** on the surface of a tensor `x`: one output surface,
    holding the op's element function of every element of `x`. -/
theorem run_oneSrc {α : Type} [PeScalar α] (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hop : op.isTwoSource = false) (hG : PeGeomOk op d) (hd : DimsInRange d) (hplane : surfPlane d ≤ maxU32Nat)
    (x : Tensor α d) :
    ∃ y, run hwx info #[surfaceOf d x] = .ok #[y] ∧
      ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), elem d y ch r col = (x.bget ch r col).map (peOneSrcFn op) := by
  have hg := peGeom_oneSrc d hop
  have hS := h.oneSrc hop
  generalize info.surfaces[0]! = sIn at hS
  generalize info.surfaces[1]! = sOut at hS
  have hT := h.taskRegs (hg ▸ hd)
  have hSrc := h.src1Port (hg ▸ hd.2.2.1) (hg ▸ hplane) "x" sIn "source port" (hg ▸ hS.bar_input) (hg ▸ hS.input)
  have hDst := h.resPort (hg ▸ hd.2.2.1) (hg ▸ hplane) "y" sOut "result port" (hg ▸ hS.bar_output) (hg ▸ hS.output)
  rw [hg] at hT hSrc hDst
  have e := runOneSrc_ok info task.writes d.c d.h d.w _ (peOneSrcRegs op) (peOneSrcFn (α := α) op) sIn sOut _ _
    (surfaceOf d x) hT (h.known _ (peWrites_oneSrc_known target d t hop))
    (by simp (decide := true) [hS.surfaces, Array.filter, hS.input.direction, hS.output.direction])
    (by simp (decide := true) [hS.surfaces, Array.filter, hS.input.direction, hS.output.direction]) hSrc hDst
    (checkPort_surfPort d "x" .input sIn hS.input hd.1 hd.2.2.1 _)
    (checkPort_surfPort d "y" .output sOut hS.output hd.1 hd.2.2.1 _) (by simp [surfaceOf, hS.input.span])
    (allCoords_of_forall _ _ _ _ fun ch y col hch hy hcol => by
      rw [surfPort_offset]
      exact Option.isSome_iff_exists.mpr ⟨_, elem_surfaceOf d x ⟨ch, hch⟩ ⟨y, hy⟩ ⟨col, hcol⟩⟩)
  refine ⟨_, ?_, elem_oneSrcOut d x (peOneSrcFn op)⟩
  rw [h.run_oneSrcBody hop hG]
  unfold elem
  simpa only [surfPort_offset, hS.output.span, PeGeom.oneSrc_out, PeGeom.oneSrc_src1] using e

/-! ## Two-source ops -/

/-- **The run of a two-source program**, stated on its hardware sources: source 1 is the
    surface `S1` of shape `(peGeom op d).src1` holding `t1`, source 2 the surface `S2` of shape
    `s2` holding `t2`. The output surface holds the op of the broadcast reads of `t1` and `t2`. -/
theorem run_twoSrc {α : Type} [PeScalar α] (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hV : (peGeom op d).Valid target t) (hP : (peGeom op d).PlaneFits) {s2 : TensorDims} {b2 : UInt8}
    (hg : (peGeom op d).src2 = some (s2, b2)) (bop : BinaryOp)
    (hOp : peOpBlock op = [{ byteAddr := regPeOp, value := binaryOpWord bop }])
    (S1 S2 SOut : ValidatedSurface) (n1 n2 nOut : String)
    (hB1 : resolveBarTarget info (peGeom op d).bar1 = .ok (.surface S1))
    (hS1 : PeSurface (peGeom op d).src1 n1 .input S1)
    (hB2 : resolveBarTarget info b2 = .ok (.surface S2)) (hS2 : PeSurface s2 n2 .input S2)
    (hBO : resolveBarTarget info (peGeom op d).resBar = .ok (.surface SOut))
    (hSO : PeSurface (peGeom op d).out nOut .output SOut)
    (inputs : Array (Surface α)) (t1 : Tensor α (peGeom op d).src1) (t2 : Tensor α s2)
    (hIns : (info.surfaces.filter (·.direction == .input)).size = 2)
    (hOuts : (info.surfaces.filter (·.direction == .output)).size = 1)
    (hSize : inputs.size = 2)
    (hCells : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hI1 : inputFor (info.surfaces.filter (·.direction == .input)) inputs S1 = .ok (surfaceOf _ t1))
    (hI2 : inputFor (info.surfaces.filter (·.direction == .input)) inputs S2 = .ok (surfaceOf s2 t2)) :
    ∃ y, run hwx info inputs = .ok #[y] ∧
      ∀ (ch : Fin (peGeom op d).out.c) (r : Fin (peGeom op d).out.h) (col : Fin (peGeom op d).out.w),
        elem (peGeom op d).out y ch r col =
          (t1.bget ch r col).bind fun a => (t2.bget ch r col).map fun b => bop.apply a b := by
  have hTwo : (peGeom op d).twoSrc = true := by simp [PeGeom.twoSrc, hg]
  have hDims2 : (peGeom op d).src2Dims = some s2 := by simp [PeGeom.src2Dims, hg]
  obtain ⟨hdo, hd1, hSh, -⟩ := (validatePeTiling_ok_iff target _ _ _ t).mp hV
  rw [hDims2] at hSh
  obtain ⟨hd2, hCompat, hOut⟩ := hSh
  obtain ⟨hInto1, hInto2⟩ := bcastInto_of_compat hd1 hd2 hCompat
  rw [← hOut] at hInto1 hInto2
  have hD := h.taskDecoded
  have hT := h.taskRegs hdo
  rw [hTwo] at hD hT
  have hPl : surfPlane (peGeom op d).out ≤ maxU32Nat := hP
  have hPl1 := Nat.le_trans (pePlane_le (hInto1.le hdo).1 (hInto1.le hdo).2) hPl
  have hPl2 := Nat.le_trans (pePlane_le (hInto2.le hdo).1 (hInto2.le hdo).2) hPl
  obtain ⟨hD1, hD2⟩ := srcDims_peBcastWord _ _ _ hInto1 hInto2
  have e := runTwoSrc_ok info task.writes _ _ _ _ _ _ _ _ _ _ bop (peBcastWord (peGeom op d).out (peGeom op d).src1 s2)
    S1 S2 SOut _ _ _ inputs _ _ hT
    (h.writes_of_mem (by simp [peWrites, mem_peTaskWrites, hOp, plainKey]))
    (h.known _ (peTaskWrites_known target op _ t _ (by simp [hTwo]) fun a ha => by
      rw [peOpAddrs, hOp] at ha
      obtain rfl : a = regPeOp := by simpa using ha
      decide))
    (h.writes_of_mem (by simp [peWrites, mem_peTaskWrites, PeGeom.src2Part, hg, peBcastBlock, plainKey])) hD1 hD2
    (h.writes_of_mem (by simp [peWrites, mem_peTaskWrites, PeGeom.src2Part, hg, peDmaFmt, plainKey])) hIns hOuts
    (h.src1Port hd1.2.2.1 hPl1 n1 S1 _ hB1 hS1) (h.src2Port hg hd2.2.2.1 hPl2 n2 S2 _ hB2 hS2)
    (h.resPort hdo.2.2.1 hPl nOut SOut _ hBO hSO)
    (checkPort_surfPort _ n1 .input S1 hS1 hd1.1 hd1.2.2.1 _) (checkPort_surfPort _ n2 .input S2 hS2 hd2.1 hd2.2.2.1 _)
    (checkPort_surfPort _ nOut .output SOut hSO hdo.1 hdo.2.2.1 _) hSize hCells hI1 hI2
    (allCoords_of_forall _ _ _ _ fun ch y x hch hy hx => by
      obtain ⟨a1, a2, a3⟩ := hInto1.idx hch hy hx
      obtain ⟨c1, c2, c3⟩ := hInto2.idx hch hy hx
      have e1 := elem_surfaceOf_bget _ t1 a1 a2 a3
      have e2 := elem_surfaceOf_bget _ t2 c1 c2 c3
      unfold elem at e1 e2
      rw [surfPort_offset, surfPort_offset, e1, e2, Tensor.bget_isSome t1 a1 a2 a3, Tensor.bget_isSome t2 c1 c2 c3]
      rfl)
  refine ⟨_, ?_, elem_twoSrcOut _ _ _ t1 t2 hInto1 hInto2 _⟩
  rw [hD.run_binary]
  unfold elem
  simpa only [surfPort_offset, hSO.span] using e

end PeProgramEmitted

end Vane.Proofs.Core
