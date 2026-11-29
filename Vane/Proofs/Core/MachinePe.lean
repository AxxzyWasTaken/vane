import Vane.Proofs.Core.MachineRun

/-!
# The emitted unary PE task in the machine model

Connects P1's `PeProgramEmitted` to the hypotheses of `run_unaryTask`: every lookup the model
performs is a membership in the explicit list `peWrites`, the two base pairs resolve to
the input and output surface, and both ports are `surfPort d`. `PeProgramEmitted.run_eq` is the
resulting run; `unaryOut_surface_elem` reads one element of its output.

`abs` and `square` enter through `peUnaryOp` only; direct and staged tilings through the
direct flag of `UnaryTask`, which the model does not read.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.HwxRoundTrip

/-! ## Lookups in `peWrites` -/

/-- The modelled op a unary `PeOp` lowers to. -/
def peUnaryOp : PeOp → UnaryOp
  | .square => .square
  | _ => .abs

theorem peOpBlock_unary (op : PeOp) (hop : op = .abs ∨ op = .square) :
    peOpBlock op = [{ byteAddr := regPeOp, value := unaryOpWord (peUnaryOp op) }] := by
  rcases hop with rfl | rfl <;> rfl

theorem unary_oneSrc {op : PeOp} (hop : op = .abs ∨ op = .square) : op.isTwoSource = false := by
  rcases hop with rfl | rfl <;> rfl

theorem peUnarySem_eq {α : Type} [PeScalar α] (op : PeOp) (hop : op = .abs ∨ op = .square) (v : α) :
    peUnarySem op v = some ((peUnaryOp op).apply v) := by
  rcases hop with rfl | rfl <;> rfl

/-- Every register a unary PE task writes is in the model's register set. -/
theorem peUnaryWrites_known (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hop : op = .abs ∨ op = .square) :
    ∀ a ∈ (peWrites target op d t).map (·.1), a ∈ knownRegs := by
  rw [peWrites_oneSrc target d t (unary_oneSrc hop), peTaskWrites_addrs, peOpAddrs, peOpBlock_unary op hop]
  cases (PeGeom.oneSrc d).l2 target t |>.direct <;>
    simp only [PeGeom.oneSrc_twoSrc, List.map_cons, List.map_nil] <;>
    decide

namespace PeProgramEmitted

variable {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray} {info : HwxInfo}
  {text : ByteArray} {task : DecodedTask} {nWords : Nat}

/-- A member of `peWrites` is what the lookup of its address finds. -/
theorem writes_of_mem (h : PeProgramEmitted target op d t hwx info text task nWords)
    {a : Nat} {v : UInt32} {s : Option UInt8} (hk : (a, v, s) ∈ peWrites target op d t) :
    Writes task.writes a v s := by
  have hf := h.find? (fun k => k.1 == a)
  rw [find?_addr_of_mem (peWrites_nodup target op d t) hk] at hf
  obtain ⟨w, hw, hkey⟩ := Option.map_eq_some_iff.mp hf
  simp only [writeKey, Prod.mk.injEq] at hkey
  exact ⟨w, hw, hkey.2.1, hkey.2.2⟩

/-- Proves a membership in the writes of a unary task by looking in the named block. -/
local macro "pe_mem" hop:ident blk:ident : tactic =>
  `(tactic| simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc $hop:ident), $blk:ident, plainKey])

/-- The decoded task is a one-source unary task of shape `d`, in the model's reading. -/
theorem unaryTask (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square)
    (hd : 1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535) :
    UnaryTask task.writes d.c d.h d.w (peUnaryOp op) (computePeL2Layout target d d none t).direct where
  nodup := h.addr_nodup
  known := by
    have hf := h.find? (fun k => !knownRegs.contains k.1)
    rw [List.find?_eq_none.mpr fun k hk => by
      simpa using peUnaryWrites_known target op d t hop k.1 (List.mem_map_of_mem hk)] at hf
    exact Option.map_eq_none_iff.mp hf
  c_pos := hd.1
  c_le := by unfold maxU32Nat; omega
  h_pos := hd.2.2.1
  h_le := hd.2.2.2.1
  w_pos := hd.2.2.2.2.1
  w_le := hd.2.2.2.2.2
  peCommon := h.writes_of_mem (by pe_mem hop peDimsBlock)
  peOp := h.writes_of_mem (by simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc hop), peOpBlock_unary op hop])
  win := h.writes_of_mem (by pe_mem hop peDimsBlock)
  hin := h.writes_of_mem (by pe_mem hop peDimsBlock)
  cin := h.writes_of_mem (by pe_mem hop peDimsBlock)
  wout := h.writes_of_mem (by pe_mem hop peDimsBlock)
  hout := h.writes_of_mem (by pe_mem hop peDimsBlock)
  cout := h.writes_of_mem (by pe_mem hop peDimsBlock)
  batch := h.writes_of_mem (by pe_mem hop peDimsBlock)
  src1Cfg := h.writes_of_mem (by pe_mem hop peSrcCfgBlock)
  src2Cfg := h.writes_of_mem (by pe_mem hop peSrcCfgBlock)
  resCfg := h.writes_of_mem (by pe_mem hop peResL2Block)
  src1Fmt := h.writes_of_mem (by pe_mem hop peDmaFmt)
  resFmt := h.writes_of_mem (by pe_mem hop peResDmaBlock)

theorem classify (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square)
    (hd : 1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535) :
    classifyTask task = .peOp :=
  classifyTask_peOp task
    (h.writes_of_mem (v := t.k.toUInt32 ||| (peTileM false t.k t.tileHeight).toUInt32 <<< 4) (s := none)
      (by pe_mem hop peDimsBlock))
    (h.unaryTask hop hd).peCommon

/-- A base pair tagged with a slot that resolves to a surface of the compiler's layout decodes
    to that surface and `surfPort d`. Both DMA ports of the task are instances. -/
theorem decodePort_surfPort (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hh : 1 ≤ d.h) (hplane : surfPlane d ≤ maxU32Nat) (lo hi rowA planeA : Nat) (slot : UInt8) (name : String)
    (dir : SurfaceDirection) (s : ValidatedSurface) (label : String)
    (hLo : (lo, 0, some slot) ∈ peWrites target op d t) (hHi : (hi, 0, some slot) ∈ peWrites target op d t)
    (hRow : (rowA, (surfRow d).toUInt32, none) ∈ peWrites target op d t)
    (hPlane : (planeA, (surfPlane d).toUInt32, none) ∈ peWrites target op d t)
    (hBar : resolveBarTarget info slot = .ok (.surface s)) (hS : PeSurface d name dir s) :
    decodePort info task.writes lo hi rowA planeA dir label = .ok (s, surfPort d) := by
  have hrow : surfRow d ≤ maxU32Nat := Nat.le_trans (Nat.le_mul_of_pos_left _ hh) hplane
  rw [decodePort_ok info task.writes lo hi rowA planeA dir label slot s (h.writes_of_mem hLo) (h.writes_of_mem hHi)
    hBar hS.direction (h.writes_of_mem hRow) (h.writes_of_mem hPlane)]
  simp [surfPort, u32_toNat_of_le _ hrow, u32_toNat_of_le _ hplane]

/-- **The run of the emitted program** on the surface of a tensor `x`: one output surface,
    tabulated through `surfPort d` on both sides. -/
theorem run_eq {α : Type} [PeScalar α]
    (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square)
    (hd : 1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535)
    (hplane : surfPlane d ≤ maxU32Nat) (x : Tensor α d) :
    run hwx info #[surfaceOf d x] = .ok #[unaryOut (peUnaryOp op) (surfPort d) (surfPort d) d.c d.h d.w
      (surfSpan d / 2) (surfaceOf d x)] := by
  have hS := h.oneSrc (unary_oneSrc hop)
  generalize info.surfaces[0]! = sIn at hS
  generalize info.surfaces[1]! = sOut at hS
  have hSrc := h.decodePort_surfPort hd.2.2.1 hplane regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride 6 "x" .input sIn "source port" (by pe_mem hop peBarKeys) (by pe_mem hop peBarKeys)
    (by simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc hop), peDmaStrides, plainKey, surfRow])
    (by simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc hop), peDmaStrides, plainKey, surfPlane, surfRow])
    hS.bar_input hS.input
  have hDst := h.decodePort_surfPort hd.2.2.1 hplane regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride 7 "y" .output sOut "result port" (by pe_mem hop peBarKeys) (by pe_mem hop peBarKeys)
    (by simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc hop), peResDmaBlock, peDmaStrides, plainKey, surfRow])
    (by simp [mem_peWrites_oneSrc _ _ _ (unary_oneSrc hop), peResDmaBlock, peDmaStrides, plainKey, surfPlane, surfRow])
    hS.bar_output hS.output
  rw [← hS.output.span]
  refine run_unaryTask hwx info text task d.c d.h d.w _ _ sIn sOut _ _ _ h.text_slice h.decoded (h.classify hop hd)
    (h.unaryTask hop hd) ?_ ?_ hSrc hDst
    (checkPort_surfPort d "x" .input sIn hS.input hd.1 hd.2.2.1 _)
    (checkPort_surfPort d "y" .output sOut hS.output hd.1 hd.2.2.1 _) ?_ ?_
  iterate 2 simp (decide := true) [hS.surfaces, Array.filter, hS.input.direction, hS.output.direction]
  · simp [surfaceOf, hS.input.span]
  · refine allCoords_of_forall _ _ _ _ fun ch y col hch hy hcol => ?_
    rw [surfPort_offset]
    exact Option.isSome_iff_exists.mpr ⟨_, elem_surfaceOf d x ⟨ch, hch⟩ ⟨y, hy⟩ ⟨col, hcol⟩⟩

end PeProgramEmitted

/-- One element of the emitted program's output surface. -/
theorem unaryOut_surface_elem {α : Type} [PeScalar α] (uop : UnaryOp) (d : TensorDims) (x : Tensor α d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elem d (unaryOut uop (surfPort d) (surfPort d) d.c d.h d.w (surfSpan d / 2) (surfaceOf d x)) ch r col =
      some (uop.apply (x ch r col)) := by
  obtain ⟨hlt, h2⟩ := surfOffset_cell d ch.isLt r.isLt col.isLt
  have hco : (surfPort d).coordOf d.c d.h d.w (2 * (surfOffset d ch r col / 2)) = some (ch.val, r.val, col.val) := by
    rw [h2, ← surfPort_offset]
    exact Port.coordOf_offset (surfPort d) (surfRow_ge d) (Nat.le_refl _) ch.isLt r.isLt col.isLt
  unfold elem
  rw [unaryOut_getD _ _ _ _ _ _ _ _ hlt hco, surfPort_offset]
  exact congrArg (Option.map uop.apply) (elem_surfaceOf d x ch r col)

end Vane.Proofs.Core
