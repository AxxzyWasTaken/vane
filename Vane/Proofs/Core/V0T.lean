import Vane.Proofs.Core.SuccessTiling
import Vane.Proofs.Core.SuccessStream
import Vane.Proofs.Core.SuccessHwx
import Vane.Proofs.Core.SuccessSections
import Vane.Proofs.Core.VerifyPe
import Vane.Spec.Frozen

/-!
# Core v0: `T_v0` and `S0_v0`

`t_v0 : Vane.Spec.T_v0`: `compilePe` succeeds on every input in `PeCoreSupported`. With
`compilePe` as a pipeline (`compilePe_eq`), the proof is one success fact per stage:

1. `choosePeTiling_ok` (`SuccessTiling`): conjunct (B) gives a legal tiling;
2. `lowerPeTask_of_valid`, `makeFp16Surface_ok_iff` (P1): the task and the two surfaces;
   conjunct (A) bounds the DMA plane stride and the surface span;
3. `emitProgram_peUnary_ok`: packing and stream encoding (`SuccessStream`), `emitHwx`
   (`SuccessHwx`, conjunct (A) is its address-space condition), `validateHwx` (the container
   round trip), the load sections (`SuccessSections`);
4. `verifyHwxTasks_peUnary` (`VerifyPe`): the verifier accepts the task `emitProgram_pe_emits`
   describes.

`s0_v0 : Vane.Spec.S0_v0` holds for every op: `compilePe` runs the verifier on the container it
returns (`PeEmitted.verified`).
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
open Vane.Proofs.HwxRoundTrip

/-- `emitProgram` succeeds on the unary PE program whose surface span fits the address space
    (conjunct (A) of `PeCoreSupported`). -/
theorem emitProgram_peUnary_ok (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) (sX sY : SurfaceSpec)
    (hop : op = .abs ∨ op = .square)
    (hsX : makeFp16Surface target "x" "input_x" .input d.c d.h d.w = .ok sX)
    (hsY : makeFp16Surface target "y" "output_y" .output d.c d.h d.w = .ok sY)
    (hA : 2 * alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 + 0x8000 ≤ 0x20000000) :
    ∃ e, emitProgram (peProgramSpec target (peTaskDesc target op (.oneSrc d) t) #[sX, sY]) = .ok e := by
  obtain ⟨pr, br, enc, hPack, hW, hEnc, hRec1, hRec2, hSz⟩ := peUnary_stream_ok target op d t hop
  obtain ⟨hwx, hHwx⟩ := emitHwx_pe_ok target (peTaskDesc target op (.oneSrc d) t) d sX sY _ enc hsX hsY hEnc
    ⟨hRec1, hRec2⟩ (by omega) hA
  obtain ⟨info, hInfo, -, -⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain ⟨secs, hSecs, hVal⟩ := sections_pe_ok target op d t sX sY pr br hwx info hop hsX hsY hPack hHwx hInfo
  have hHdr := (encodeTaskHeaderMulti_single_pe target (9 + recordWordsCount (pr ++ br)) _).mpr
    ⟨by omega, hW, rfl⟩
  have hOv : header4Override (peTaskDesc target op (.oneSrc d) t) = none := by
    simp [header4Override, peTaskDesc]
  refine ⟨{ hwx := hwx, info := info, sections := secs }, ?_⟩
  rw [emitProgram_single_eq _ (peTaskDesc target op (.oneSrc d) t) 0 rfl rfl rfl rfl]
  simp only [show (peTaskDesc target op (.oneSrc d) t).plainWrites = pePlain target op (.oneSrc d) t from rfl,
    show (peTaskDesc target op (.oneSrc d) t).barWrites = peBar target (.oneSrc d) t from rfl, hPack, hwx_ok_bind,
    hOv]
  refine except_bind_ok_intro hHdr ?_
  refine except_bind_ok_intro hEnc ?_
  refine except_bind_ok_intro hHwx ?_
  refine except_bind_ok_intro hInfo ?_
  refine except_bind_ok_intro hSecs ?_
  exact except_bind_ok_intro hVal rfl

/-- **T**: `compilePe` succeeds on every input in `PeCoreSupported`. -/
theorem t_v0 : Vane.Spec.T_v0 := by
  intro target op d ⟨hop, hc1, hc, hh1, hh, hw1, hw, hA, hB⟩
  have hd : 1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535 := ⟨hc1, hc, hh1, hh, hw1, hw⟩
  obtain ⟨t, hT, hV⟩ := choosePeTiling_ok target d hd (peFit_of_supported target d hB)
  have hge := Vane.Proofs.alignUp_ge (d.c * d.h * alignUp (2 * d.w) 64) 0x4000
  have hPlaneLe : d.h * alignUp (2 * d.w) 64 ≤ d.c * d.h * alignUp (2 * d.w) 64 := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hc1
  have hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat := by
    unfold maxU32Nat; show d.h * alignUp (2 * d.w) 64 ≤ _; omega
  have hSurf : ∀ name sym dir, ∃ s, makeFp16Surface target name sym dir d.c d.h d.w = .ok s := fun name sym dir =>
    ⟨_, (makeFp16Surface_ok_iff target name sym dir d.c d.h d.w _).mpr ⟨hc1, hh1, hw1,
      by unfold maxU32Nat; omega, by unfold maxU32Nat; omega, by unfold maxU32Nat; omega,
      by rw [← Nat.mul_assoc]; unfold maxU64Nat; show alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 ≤ _; omega,
      rfl⟩⟩
  obtain ⟨sX, hsX⟩ := hSurf "x" "input_x" .input
  obtain ⟨sY, hsY⟩ := hSurf "y" "output_y" .output
  have hOne : peGeom op d = .oneSrc d := by rcases hop with rfl | rfl <;> rfl
  have hGeom : PeGeomOk op d := by rcases hop with rfl | rfl <;> exact hd
  have hMk : peMakeSurfaces target op d = .ok #[sX, sY] := by
    rcases hop with rfl | rfl <;>
      simp [peMakeSurfaces, peSurfSpecs, hsX, hsY, pure, Except.pure, bind, Except.bind]
  obtain ⟨e, hEmit⟩ := emitProgram_peUnary_ok target op d t sX sY hop hsX hsY hA
  obtain ⟨text, task, nWords, hProg⟩ := emitProgram_pe_emits target op d t _ e hMk (hOne ▸ hEmit)
  have hVer := verifyHwxTasks_peUnary hProg hop hV hplane
  rw [compilePe_eq, hOne]
  exact ⟨_, except_bind_ok_intro ((resolvePeGeometry_ok_iff op d _).mpr ⟨hGeom, rfl⟩) <|
    except_bind_ok_intro (a := t) hT <|
    except_bind_ok_intro (lowerPeTask_of_valid target op (.oneSrc d) t hV hplane) <|
    except_bind_ok_intro hMk <| except_bind_ok_intro hEmit <| except_bind_ok_intro hVer rfl⟩

/-- **S0**: every program `compilePe` returns was accepted by the verifier inside `compilePe`,
    for every op. -/
theorem s0_v0 : Vane.Spec.S0_v0 := by
  intro target op d c h
  obtain ⟨t, text, task, nWords, hE⟩ := compilePe_emits target op d none c h
  exact hE.verified

end Vane.Proofs.Core
