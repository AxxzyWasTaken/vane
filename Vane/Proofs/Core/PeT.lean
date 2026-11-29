import Vane.Proofs.Core.SuccessTiling
import Vane.Proofs.Core.SuccessStream
import Vane.Proofs.Core.SuccessHwx
import Vane.Proofs.Core.SuccessSections
import Vane.Proofs.Core.VerifyPe
import Vane.Spec.FrozenPe

/-!
# Core v0.1: `T_pe`

`t_pe : Vane.Spec.T_pe`: `compilePe` (default tiling) succeeds on every input in `PeSupported`,
for every `PeOp`.

`compilePe_ok_of_ready` is the whole argument, for a task of any op, from four conditions
(`PeReady`): the shapes pass `resolvePeGeometry`, some strip exponent has a tile height that fits
the L2, every surface fits a 256 MiB segment, and the surfaces plus `__TEXT` fit the 512 MiB
address space. With `compilePe` as a pipeline (`compilePe_eq`) it is one success fact per stage:

1. `choosePeTiling_ok` (`SuccessTiling`): a legal tiling;
2. `lowerPeTask_of_valid`, `peMakeSurfaces_ok_iff` (P1): the task and the surfaces;
3. `emitProgram_pe_ok`: packing and stream encoding (`SuccessStream`), `emitHwx` (`SuccessHwx`),
   `validateHwx` (the container round trip), the load sections (`SuccessSections`);
4. `verifyHwxTasks_pe` (`VerifyPe`): the verifier accepts the task `emitProgram_pe_emits`
   describes.

The op enters only through `PeReady`: `peReady_oneSrc` derives it from
`Vane.Spec.PeOneSrcSupported` (`abs`, `square`, chain), `peReady_twoSrc` from
`Vane.Spec.PeTwoSrcSupported` (the binary ops; `rev` only selects which shape is hardware
source 1).
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Sections
open Vane.Program
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Proofs.HwxRoundTrip

/-! ## Shapes and surfaces of a task -/

theorem bcastDims_inRange {x z : TensorDims} (hx : DimsInRange x) (hz : DimsInRange z) :
    DimsInRange (bcastDims x z) := by
  unfold DimsInRange bcastDims at *
  dsimp only
  omega

theorem bcastDims_comm (x z : TensorDims) : bcastDims x z = bcastDims z x := by
  simp only [bcastDims, Nat.max_comm]

theorem bcastCompat_symm {x z : TensorDims} (h : BcastCompat x z) : BcastCompat z x := by
  unfold BcastCompat at *
  omega

/-- The geometry of an accepted input: shapes in range and fitting each other. -/
theorem peGeom_shapes {op : PeOp} {d : TensorDims} (h : PeGeomOk op d) :
    DimsInRange (peGeom op d).out ∧ DimsInRange (peGeom op d).src1 ∧
      PeShapesOk (peGeom op d).out (peGeom op d).src1 (peGeom op d).src2Dims := by
  rcases op with _ | _ | _ | ⟨b, xd, zd, _ | _⟩
  case binary.false => exact ⟨bcastDims_inRange h.1 h.2.1, h.1, h.2.1, h.2.2, rfl⟩
  case binary.true =>
    exact ⟨bcastDims_inRange h.1 h.2.1, h.2.1, h.1, bcastCompat_symm h.2.2, bcastDims_comm xd zd⟩
  case chain => exact ⟨h.1, h.1, rfl⟩
  all_goals exact ⟨h, h, rfl⟩

/-- Every surface of an accepted input has its shape in range, and one of them is the output. -/
theorem peSurfSpecs_dims {op : PeOp} {d : TensorDims} (h : PeGeomOk op d) :
    (∀ p ∈ peSurfSpecs op d, DimsInRange p.dims) ∧ ∃ p ∈ peSurfSpecs op d, p.dims = (peGeom op d).out := by
  rcases op with _ | _ | _ | ⟨b, xd, zd, rev⟩
  case binary =>
    refine ⟨?_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
    simp only [peSurfSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨h.1, h.2.1, bcastDims_inRange h.1 h.2.1⟩
  case chain =>
    refine ⟨?_, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
    simp only [peSurfSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨h.1, h.1⟩
  all_goals
    refine ⟨?_, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
    simp only [peSurfSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨h, h⟩

/-! ## `emitProgram` -/

/-- **`emitProgram` succeeds on every PE program** whose surfaces fit the address space: packing,
    stream encoding, `emitHwx`, `validateHwx` and the load sections. -/
theorem emitProgram_pe_ok (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hOk : ∀ p ∈ peSurfSpecs op d, p.Ok)
    (hSeg : ∀ p ∈ peSurfSpecs op d, surfAlloc p.dims ≤ 0x10000000)
    (hVm : ((peSurfSpecs op d).map fun p => surfAlloc p.dims).sum + 0x8000 ≤ 0x20000000) :
    ∃ e, emitProgram (peProgramSpec target (peTaskDesc target op (peGeom op d) t)
      ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray) = .ok e := by
  obtain ⟨pr, br, enc, hPack, hEncAll, hW, hEnc, hRec1, hRec2, hSz⟩ :=
    pe_stream_ok target op (peGeom op d) t (peGeom_barsOk op d)
  obtain ⟨hwx, hHwx⟩ := emitHwx_pe_ok target (peTaskDesc target op (peGeom op d) t) op d _ enc hOk hEnc
    ⟨hRec1, hRec2⟩ (by omega) hSeg hVm
  obtain ⟨info, hInfo, -, -⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain ⟨secs, hSecs, hVal⟩ := sections_pe_ok target op d t pr br hwx info hPack hEncAll hHwx hInfo
  have hHdr := (encodeTaskHeaderMulti_single_pe target (9 + recordWordsCount (pr ++ br)) _).mpr
    ⟨by omega, hW, rfl⟩
  have hOv : header4Override (peTaskDesc target op (peGeom op d) t) = none := by
    simp [header4Override, peTaskDesc]
  refine ⟨{ hwx := hwx, info := info, sections := secs }, ?_⟩
  rw [emitProgram_single_eq _ (peTaskDesc target op (peGeom op d) t) 0 rfl rfl rfl rfl]
  simp only [show (peTaskDesc target op (peGeom op d) t).plainWrites = pePlain target op (peGeom op d) t from rfl,
    show (peTaskDesc target op (peGeom op d) t).barWrites = peBar target (peGeom op d) t from rfl, hPack,
    hwx_ok_bind, hOv]
  refine except_bind_ok_intro hHdr ?_
  refine except_bind_ok_intro hEnc ?_
  refine except_bind_ok_intro hHwx ?_
  refine except_bind_ok_intro hInfo ?_
  refine except_bind_ok_intro hSecs ?_
  exact except_bind_ok_intro hVal rfl

/-! ## `compilePe` -/

/-- The conditions under which `compilePe` (default tiling) succeeds on `op` and `d`, one per
    kind of failure: the shapes pass `resolvePeGeometry`; some strip exponent `k ∈ 5..peMaxK` has a
    tile height that fits the 2 MiB L2; every surface fits a 256 MiB segment; the surfaces plus
    `__TEXT` fit the 512 MiB non-guard address space. -/
structure PeReady (target : Target) (op : PeOp) (d : TensorDims) : Prop where
  geom : PeGeomOk op d
  fit : ∃ k, 5 ≤ k ∧ k ≤ peMaxK (peGeom op d).src2Dims.isSome ∧
    PeKFits target (peGeom op d).out (peGeom op d).src1 (peGeom op d).src2Dims k
  seg : ∀ p ∈ peSurfSpecs op d, surfAlloc p.dims ≤ 0x10000000
  vm : ((peSurfSpecs op d).map fun p => surfAlloc p.dims).sum + 0x8000 ≤ 0x20000000

/-- **`compilePe` succeeds** on every ready input, for every op. -/
theorem compilePe_ok_of_ready {target : Target} {op : PeOp} {d : TensorDims} (h : PeReady target op d) :
    ∃ c, compilePe target op d = .ok c := by
  obtain ⟨hOut, hSrc1, hShapes⟩ := peGeom_shapes h.geom
  obtain ⟨hDims, pOut, hpOut, hpDims⟩ := peSurfSpecs_dims h.geom
  obtain ⟨t, hT, hV⟩ := choosePeTiling_ok target _ _ _ hOut hSrc1 hShapes h.fit
  have hAlloc : ∀ p ∈ peSurfSpecs op d,
      alignUp (p.dims.c * (p.dims.h * alignUp (2 * p.dims.w) dmaLineBytes)) pageSize ≤ 0x10000000 := fun p hp => by
    rw [← Nat.mul_assoc]
    exact h.seg p hp
  have hOk : ∀ p ∈ peSurfSpecs op d, p.Ok := fun p hp => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDims p hp
    exact ⟨h1, h3, h5, by unfold maxU32Nat; omega, by unfold maxU32Nat; omega, by unfold maxU32Nat; omega,
      Nat.le_trans (hAlloc p hp) (by decide)⟩
  have hplane : (peGeom op d).PlaneFits := by
    have hA := hAlloc pOut hpOut
    have hge := Vane.Proofs.alignUp_ge (pOut.dims.c * (pOut.dims.h * alignUp (2 * pOut.dims.w) dmaLineBytes)) pageSize
    have hc := (hDims pOut hpOut).1
    have hLe : pOut.dims.h * alignUp (2 * pOut.dims.w) dmaLineBytes ≤
        pOut.dims.c * (pOut.dims.h * alignUp (2 * pOut.dims.w) dmaLineBytes) := Nat.le_mul_of_pos_left _ hc
    unfold PeGeom.PlaneFits maxU32Nat
    rw [← hpDims]
    omega
  have hMk := (peMakeSurfaces_ok_iff target op d _).mpr ⟨hOk, rfl⟩
  obtain ⟨e, hEmit⟩ := emitProgram_pe_ok target op d t hOk h.seg h.vm
  obtain ⟨text, task, nWords, hProg⟩ := emitProgram_pe_emits target op d t _ e hMk hEmit
  have hVer := verifyHwxTasks_pe hProg h.geom hV hplane
  rw [compilePe_eq]
  exact ⟨_, except_bind_ok_intro ((resolvePeGeometry_ok_iff op d _).mpr ⟨h.geom, rfl⟩) <|
    except_bind_ok_intro (a := t) hT <|
    except_bind_ok_intro (lowerPeTask_of_valid target op (peGeom op d) t hV hplane) <|
    except_bind_ok_intro hMk <| except_bind_ok_intro hEmit <| except_bind_ok_intro hVer rfl⟩

/-! ## The domains -/

/-- A one-source op in `PeOneSrcSupported` is ready: conjunct (A) bounds the two surfaces,
    conjunct (B) gives the strip exponent. -/
theorem peReady_oneSrc {target : Target} {op : PeOp} {d : TensorDims} (hop : op.isTwoSource = false)
    (hG : PeGeomOk op d) (h : PeOneSrcSupported target d) : PeReady target op d := by
  obtain ⟨-, -, hh1, -, -, -, hA, hB⟩ := h
  have hS : peSurfSpecs op d = [⟨"x", "input_x", .input, d⟩, ⟨"y", "output_y", .output, d⟩] := by
    cases op <;> first | rfl | cases hop
  have hge := Vane.Proofs.alignUp_ge (d.c * d.h * alignUp (2 * d.w) 64) 0x4000
  refine ⟨hG, ?_, ?_, ?_⟩
  · rw [peGeom_oneSrc d hop]
    exact peFit_of_oneSrc target d hh1 hB
  · rw [hS]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_self]
    show alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 ≤ _
    omega
  · rw [hS]
    show alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 + (alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 + 0) +
      0x8000 ≤ _
    omega

theorem alignUp_page_mono {a b : Nat} (h : a ≤ b) : alignUp a 0x4000 ≤ alignUp b 0x4000 := by
  unfold alignUp
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  split <;> split <;> omega

/-- A surface no larger on any axis is allocated no more bytes. -/
theorem surfAlloc_mono {a b : TensorDims} (hc : a.c ≤ b.c) (hh : a.h ≤ b.h) (hw : a.w ≤ b.w) :
    surfAlloc a ≤ surfAlloc b :=
  alignUp_page_mono (Nat.mul_le_mul (Nat.mul_le_mul hc hh) (alignUp_line_mono (Nat.mul_le_mul_left 2 hw)))

/-- A binary op in `PeTwoSrcSupported` is ready: (A1) bounds the output surface and with it the
    inputs, (A2) the three surfaces, (B) gives the strip exponent for the hardware source order
    `rev` selects. -/
theorem peReady_twoSrc {target : Target} {b : PeBinOp} {xd zd d : TensorDims} {rev : Bool}
    (h : PeTwoSrcSupported target xd zd rev) : PeReady target (.binary b xd zd rev) d := by
  obtain ⟨hx, hz, hc, hh, hw, hA1, hA2, hB⟩ := h
  refine ⟨⟨hx, hz, hc, hh, hw⟩, ?_, ?_, ?_⟩
  · cases rev <;> exact peFit_of_twoSrc target _ _ _ hB
  · simp only [peSurfSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨Nat.le_trans (surfAlloc_mono (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..)) hA1,
      Nat.le_trans (surfAlloc_mono (Nat.le_max_right ..) (Nat.le_max_right ..) (Nat.le_max_right ..)) hA1, hA1⟩
  · show surfAlloc xd + (surfAlloc zd + (surfAlloc (bcastDims xd zd) + 0)) + 0x8000 ≤ _
    omega

/-- **T**: `compilePe` (default tiling) succeeds on every input in `PeSupported`, for every op. -/
theorem t_pe : Vane.Spec.T_pe := by
  intro target op d h
  rcases op with _ | _ | ⟨i, b, s⟩ | ⟨b, xd, zd, rev⟩
  · exact compilePe_ok_of_ready (peReady_oneSrc rfl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩ h)
  · exact compilePe_ok_of_ready (peReady_oneSrc rfl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩ h)
  · obtain ⟨hSome, h⟩ := h
    exact compilePe_ok_of_ready
      (peReady_oneSrc rfl ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, hSome⟩ h)
  · exact compilePe_ok_of_ready (peReady_twoSrc h)

end Vane.Proofs.Core
