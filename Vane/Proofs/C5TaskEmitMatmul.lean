import Vane.Proofs.C5TaskEmitMatmulEval
import Vane.Proofs.C5TaskEmitMatmulDirect

/-!
# Sub-Milestone C5b — Section 3.5: `emitNeMatmulTask` → `verifyNeMatmulTaskMulti` Soundness
-/

namespace Vane.Proofs.C5WholePass

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Ane
open Vane.Machine
open Vane.Backend.MemoryPlan
open Vane.Backend.SyncAndEmit
open Vane.Proofs.C3MemoryPlan
open Vane.Proofs.C3Sync
open Vane.Proofs.C3Emit

set_option maxHeartbeats 800000 in
private theorem emitNeMatmulTask_verifyNeMatmulTaskMulti_staged_nodyn
    (target : Target) (m k nCols m0 totalM shPref shMax srcStageBase resStageBase totalWords : Nat)
    (scaleBits : UInt16)
    (aSlot bSlot ySlot : UInt8)
    (surfA surfB surfY : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hNoReloc : info.relocPatchOffsets = #[])
    (hM : 1 ≤ m ∧ m ≤ 16) (hTotalM : m ≤ totalM)
    (hK : 2 ≤ k ∧ k ≤ 65535) (hChunk64K : matmulChunkSize k ≤ maxKernelChunkBytes)
    (hN : 1 ≤ nCols ∧ nCols ≤ 65535)
    (hScale : f16IsFinite scaleBits = true)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hCover : coverMin nCols ((128 : Nat) >>> shPref) 0 ≤ shMax)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hKernOffU32 : m0 * matmulChunkSize k ≤ maxU32Nat)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarA : resolveBarTarget info aSlot = .ok (.surface surfA))
    (hBarB : resolveBarTarget info bSlot = .ok (.surface surfB))
    (hBarY : resolveBarTarget info ySlot = .ok (.surface surfY))
    (hADir : surfA.direction = .input)
    (hACap : m0 * matmulChunkSize k + m * matmulChunkSize k ≤ min surfA.span.toNat surfA.sect.size.toNat)
    (hBDir : surfB.direction = .input) (hBH : surfB.height.toNat = 1) (hBW : surfB.width.toNat = nCols)
    (hBCap : k * alignUp (2 * nCols) 64 ≤ min surfB.span.toNat surfB.sect.size.toNat)
    (hYDir : surfY.direction = .output) (hYH : surfY.height.toNat = 1) (hYW : surfY.width.toNat = nCols)
    (hYCap : m * alignUp (2 * nCols) 64 ≤ min surfY.span.toNat surfY.sect.size.toNat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let f := ceilLog2 m
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp nCols 8) (max stripW 32)
      let sz1 := k * chs
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 nCols
      let szRes := if direct then ((1 : Nat) <<< f) * 512 else m * chs
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols) = false)
    (hDyn0 : decide (m * 1 > 1) = false) :
    let f := ceilLog2 m
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols)
    let mmPlan : MatmulTaskPlan := {
      tiling := { logNE := f, f := f, fat := 0, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := 1 },
      direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let shA : Shape4D := { n := 1, c := totalM, h := 1, w := k }
    let shB : Shape4D := { n := 1, c := k, h := 1, w := nCols }
    let shY : Shape4D := { n := 1, c := m, h := 1, w := nCols }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "matmul", logicalId := "matmul", opKind := "neMatmul",
        engine := .ne, isNeCompute := true,
        op := .neMatmul 1 m k nCols false false scaleBits m0 totalM,
        tilePlan := .neMatmul mmPlan, inputs := #[0, 1], output := 2, outShape := shY
      },
      src1Storage := .surface 1 .input bSlot 0 {} shB,
      src2Storage? := none,
      resStorage := .surface 2 .output ySlot 0 {} shY,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      kernStorage? := some (.surface 0 .input aSlot 0 {} shA)
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (f + 1) true true 0 none none = .ok hdr ∧
      verifyNeMatmulTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neMatmul ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  intro f direct mmPlan shA shB shY pt sync
  have hDirEq : direct = false := hDirEq0
  let stripW := (128 : Nat) >>> shPref
  let chs := 2 * min (alignUp nCols 8) (max stripW 32)
  let sz1 := k * chs
  let szRes := if direct then ((1 : Nat) <<< f) * 512 else m * chs
  let chunkSize := matmulChunkSize k
  let rowBN := alignUp (2 * nCols) 64
  have hFSpec := neMatmul_m_slice_f_sound m hM.1 hM.2
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds 0 shPref (by omega) (by omega)
  have hChsPos : chs > 0 := by dsimp only [chs]; have := c5_alignUp_8_ge nCols; omega
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hChsPos
  have hDirResPos : ((1 : Nat) <<< f) * 512 > 0 := by
    have hpow : 0 < (1 : Nat) <<< f := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [f, direct, stripW, chs, sz1, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hSz1U32 : sz1 ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hChsU32 : chs ≤ maxU32Nat := by
    have : chs ≤ sz1 := Nat.le_mul_of_pos_left chs (by omega); omega
  have hChunkPos : chunkSize > 0 := by
    dsimp only [chunkSize, matmulChunkSize, dmaLineBytes]; have := c5_alignUp_64_ge (2 * k); omega
  have hChunkU32 : chunkSize ≤ maxU32Nat := by unfold maxU32Nat maxKernelChunkBytes at *; omega
  have hChunkMulU32 : ∀ s, s ≤ 16 → s * chunkSize ≤ maxU32Nat := by
    intro s hs; unfold maxU32Nat maxKernelChunkBytes at *
    have hle : s * chunkSize ≤ 16 * 65536 := Nat.mul_le_mul hs hChunk64K; omega
  have hRowBNGe : 2 * nCols ≤ rowBN := c5_alignUp_64_ge (2 * nCols)
  have hRowBN64 : rowBN % 64 = 0 := c5_alignUp_64_dvd (2 * nCols)
  have hRowBNU32 : rowBN ≤ maxU32Nat := by
    dsimp only [rowBN]; unfold alignUp
    simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    unfold maxU32Nat; split <;> omega
  have hKernOff64 : (m0 * chunkSize) % 64 = 0 := (neMatmul_kernel_offset_aligned_64 m0 k).2
  have hKernAnd : ((m0 * chunkSize) &&& 0xffffffff) = m0 * chunkSize := by
    have : m0 * chunkSize < 2 ^ 32 := by dsimp only [chunkSize] at hKernOffU32 ⊢; unfold maxU32Nat at hKernOffU32; omega
    have hm : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  have hKernHi : (m0 * chunkSize) >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; dsimp only [chunkSize] at hKernOffU32 ⊢; unfold maxU32Nat at hKernOffU32; exact Nat.div_eq_of_lt (by omega)
  have hScaleNotInf : (scaleBits.toUInt32 &&& 0x7c00) ≠ 0x7c00 := by
    unfold f16IsFinite at hScale
    intro heq
    have h1 : (scaleBits &&& 0x7c00) = 0x7c00 := by
      apply UInt16.toNat_inj.mp
      have := congrArg UInt32.toNat heq
      simpa [UInt32.toNat_and, UInt16.toNat_and] using this
    simp [h1] at hScale
  -- Encode all register words
  let isDyn : Bool := decide (m * 1 > 1)
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" nCols (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" 1 (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" 1 (by omega)
  obtain ⟨⟨wConvCfg, hConvE, hKwD, hKhD, hSxD, hSyD, hPlD, hPtD, hHxD, hVyD⟩, hNeCfgD,
    ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩⟩ := neMatmul_static_regs_sound target
  have hNeCfgE : encodeWord (neMatmulCfgLayout target) #[("dynKern", 1)] = .ok (neCfgDynValue target) := by
    cases target <;> rfl
  obtain ⟨wNeCom, hNeComE, hNCLo2, hNCShP, hNCShM, hNCShX, hNCF, hNCDyn⟩ :=
    encodeMatmulCommonWord_verifier_sound nCols shPref shMax f isDyn hSh.1 hSh.2 hFSpec.1
  obtain ⟨wNeScale, hNeScaleE, hNeScaleD⟩ := c5_neScale_u16_roundTrip scaleBits
  have hKSE := encodeMatmulKernelStageWord_verifier_sound target true isDyn 0 (by omega)
  let wKS : UInt32 := ((((((0 : UInt32) ||| ((0 : UInt32) <<< (5 : UInt32))) ||| ((1 : UInt32) <<< (6 : UInt32))) |||
    ((if true then (1 : UInt32) else (0 : UInt32)) <<< (7 : UInt32))) ||| ((1 : UInt32) <<< (9 : UInt32))) |||
    ((if target.profile.dynKernelStageBit && isDyn then (1 : UInt32) else (0 : UInt32)) <<< (10 : UInt32))) |||
    ((0 + 1 : Nat).toUInt32 <<< (16 : UInt32))
  have hKSD :
      decodeFieldChecked kernelStageDynLayout wKS "sparse" = .ok 0 ∧
      decodeFieldChecked kernelStageDynLayout wKS "kernEn" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "isLast" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "kernCfg" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "h17Dyn" = .ok (if target.profile.dynKernelStageBit && isDyn then 1 else 0) ∧
      decodeFieldChecked kernelStageDynLayout wKS "stage" = .ok 1 := by
    dsimp only [wKS]; cases target <;> cases isDyn <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wSlotExt, hSlotExtE, hSEEn, hSE20, hSEProd, hSEKeep, hSETask⟩ := c5_chunkSlotDyn_ext_roundTrip
  have hSlotProdE : ∃ w, encodeWord chunkSlotDynLayout #[
      ("enable", 1), ("on20", 0), ("produced", 1), ("keepLive", 0), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotProd, hSlotProdE⟩ := hSlotProdE
  have hSlotOffE : ∃ w, encodeWord chunkSlotDynLayout #[
      ("enable", 0), ("on20", 1), ("produced", 0), ("keepLive", 0), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotOff, hSlotOffE⟩ := hSlotOffE
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords (f + 1) true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  -- Raw `encodeWord` forms used directly by `buildMatmulTaskMulti`
  have hSrc1CfgRaw : encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeDma), ("handoffNe", 0), ("handoffPe", 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wSrc1Cfg := by
    simpa [encodeSrcPortCfgMulti] using hSrc1CfgE
  have hResCfgRaw : encodeWord resCfgMultiLayout #[
      ("mode", portModeDma), ("direct", if direct then 1 else 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wResCfg := by
    simpa [encodeResPortCfgMulti] using hResCfgE
  have hSrc1DepRaw : encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 0), ("depDist", 0), ("depKind", 0)] = .ok wSrc1Dep := by
    simpa [encodeSrcDepMulti, natToU32Checked, maxU32Nat, bind, Except.bind] using hSrc1DepE
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h1U : (1 : Nat).toUInt32 = 1 := rfl
  -- Conversions
  have hWinN : nCols.toUInt32.toNat = nCols := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : k.toUInt32.toNat = k := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCoutN : m.toUInt32.toNat = m := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFN : f.toUInt32.toNat = f := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hF1N : (f + 1).toUInt32.toNat = f + 1 := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hChsN : chs.toUInt32.toNat = chs := c5_u32_toNat_eq _ hChsU32
  have hSz1N : sz1.toUInt32.toNat = sz1 := c5_u32_toNat_eq _ hSz1U32
  have hChunkN : chunkSize.toUInt32.toNat = chunkSize := c5_u32_toNat_eq _ hChunkU32
  have hKernBN : (m0 * chunkSize).toUInt32.toNat = m0 * chunkSize := c5_u32_toNat_eq _ hKernOffU32
  have hRowBNN : rowBN.toUInt32.toNat = rowBN := c5_u32_toNat_eq _ hRowBNU32
  have hBExtEq : (k - 1) * rowBN + rowBN = k * rowBN := by cases hk : k with | zero => omega | succ k' => simp [Nat.succ_mul]
  have hYExtEq : (m - 1) * rowBN + rowBN = m * rowBN := by cases hm : m with | zero => omega | succ m' => simp [Nat.succ_mul]
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have hACapNot : ¬ (m0 * chunkSize + m * chunkSize > min surfA.span.toNat surfA.sect.size.toNat) := by
    dsimp only [chunkSize] at hACap ⊢; omega
  have hBCapNot : ¬ (k * rowBN > min surfB.span.toNat surfB.sect.size.toNat) := by
    dsimp only [rowBN] at hBCap ⊢; omega
  have hYCapNot : ¬ (m * rowBN > min surfY.span.toNat surfY.sect.size.toNat) := by
    dsimp only [rowBN] at hYCap ⊢; omega
  -- Helper lemmas for the `for s in [:16]` chunk loop with ANY symbolic `1 ≤ m ≤ 16`!
  let chunkPlain : Array RegWrite :=
    (List.range' 0 16).foldl (fun acc s =>
      if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                             { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
      else acc) #[]
  let chunkBars : Array BarRegWrite :=
    (List.range' 0 16).foldl (fun acc s =>
      if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
      else acc) #[]
  let chunkStep : Nat → Array RegWrite × Array BarRegWrite → Except String (ForInStep (Array RegWrite × Array BarRegWrite)) :=
    fun s (p, b) => do
      let mut p := p; let mut b := b
      if s < min 16 m then
        b := b.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        p := p ++ #[{ byteAddr := regChunkOffset s, value := ← natToU32Checked (s * chunkSize) s!"chunkOffset[{s}]" },
                    { byteAddr := regChunkSize s, value := ← natToU32Checked chunkSize s!"chunkSize[{s}]" }]
      pure (.yield (p, b))
  have hChunkStep : ∀ s, s < 16 → ∀ (p0 accP : Array RegWrite) (b0 accB : Array BarRegWrite),
      chunkStep s (p0 ++ accP, b0 ++ accB) =
      if s < m then
        .ok (.yield (p0 ++ (accP ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                                      { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]),
                     b0 ++ accB.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }))
      else .ok (.yield (p0 ++ accP, b0 ++ accB)) := by
    intro s hs p0 accP b0 accB
    have hMin : min 16 m = m := Nat.min_eq_right hM.2
    dsimp only [chunkStep]; rw [hMin]
    by_cases hsm : s < m
    · simp only [hsm, ↓reduceIte,
        c5_natToU32Checked_ok (s * chunkSize) _ (hChunkMulU32 s (by omega)),
        c5_natToU32Checked_ok chunkSize _ hChunkU32, bind, Except.bind, pure, Except.pure,
        Array.append_assoc]
      congr 2; rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]
    · simp only [hsm, ↓reduceIte, pure, Except.pure]
  have hChunkLoop : ∀ (p0 : Array RegWrite) (b0 : Array BarRegWrite),
      forIn (m := Except String) (List.range' 0 16) (p0, b0) chunkStep = .ok (p0 ++ chunkPlain, b0 ++ chunkBars) := by
    have hGen : ∀ (len start : Nat) (hBound : start + len ≤ 16) (p0 accP : Array RegWrite) (b0 accB : Array BarRegWrite),
        forIn (m := Except String) (List.range' start len) (p0 ++ accP, b0 ++ accB) chunkStep =
        .ok (p0 ++ (List.range' start len).foldl (fun acc s =>
              if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                                     { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
              else acc) accP,
             b0 ++ (List.range' start len).foldl (fun acc s =>
              if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
              else acc) accB) := by
      intro len
      induction len with
      | zero => intro _ _ _ _ _ _; rfl
      | succ l ih =>
        intro start hB p0 accP b0 accB
        simp only [List.range', List.forIn_cons, List.foldl_cons, hChunkStep start (by omega)]
        by_cases hsm : start < m
        · simp only [hsm, ↓reduceIte, bind, Except.bind]
          exact ih (start + 1) (by omega) p0 _ b0 _
        · simp only [hsm, ↓reduceIte, bind, Except.bind]
          exact ih (start + 1) (by omega) p0 accP b0 accB
    intro p0 b0
    simpa [chunkPlain, chunkBars] using hGen 16 0 (by omega) p0 #[] b0 #[]
  -- Symbolic 4-branch proof: `(m = 1 ∨ 2 ≤ m ≤ 16) × (direct = true ∨ false)`!
  -- Uses `c5_matmul_chunkPlain_props` and `c5_matmul_chunkBars_props` for all `1 ≤ m ≤ 16`.
  have hChunkPlainP := c5_matmul_chunkPlain_props m chunkSize payloadOff hM.2
  have hChunkBarsP := c5_matmul_chunkBars_props m wSlotExt payloadOff hM.2
  let dChunkPlain : Array DecodedWrite := chunkPlain.map (fun w => {
    byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
  })
  let dChunkBars : Array DecodedWrite := chunkBars.flatMap (fun b =>
    (Array.range b.values.size).map (fun i => {
      byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
      recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i)
    }))
  have hCP_range : ∀ w ∈ dChunkPlain.toList, 0x5560 ≤ w.byteAddr ∧ w.byteAddr < 0x55e0 := hChunkPlainP.1
  have hCP_nodup : (dChunkPlain.toList.map (·.byteAddr)).Nodup := hChunkPlainP.2.1
  have hCP_out : ∀ addr, (addr < 0x5560 ∨ 0x55e0 ≤ addr) → dChunkPlain.find? (fun w => w.byteAddr == addr) = none := hChunkPlainP.2.2.1
  have hCP_off : ∀ s, s < 16 → dChunkPlain.find? (fun w => w.byteAddr == regChunkOffset s) =
      if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) }
      else none := hChunkPlainP.2.2.2.1
  have hCP_sz : ∀ s, s < 16 → dChunkPlain.find? (fun w => w.byteAddr == regChunkSize s) =
      if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }
      else none := hChunkPlainP.2.2.2.2
  have hCB_range : ∀ w ∈ dChunkBars.toList, 0x5520 ≤ w.byteAddr ∧ w.byteAddr < 0x5560 := hChunkBarsP.1
  have hCB_nodup : (dChunkBars.toList.map (·.byteAddr)).Nodup := hChunkBarsP.2.1
  have hCB_out : ∀ addr, (addr < 0x5520 ∨ 0x5560 ≤ addr) → dChunkBars.find? (fun w => w.byteAddr == addr) = none := hChunkBarsP.2.2.1
  have hCB_sl : ∀ s, s < 16 → dChunkBars.find? (fun w => w.byteAddr == regChunkSlot s) =
      if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt,
                           barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }
      else none := hChunkBarsP.2.2.2
  -- Generic helper to discharge the 16-slot verification loop symbolically
  have hVerifyChunkLoop : ∀ (ws : Array DecodedWrite),
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkSlot s) =
        if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) } else none) →
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkOffset s) =
        if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) } else none) →
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkSize s) =
        if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) } else none) →
      forIn (m := Except String) (List.range' 0 16) () (fun s _ => do
        let slotW? := ws.find? (fun w => w.byteAddr == regChunkSlot s)
        let offW? := ws.find? (fun w => w.byteAddr == regChunkOffset s)
        let sizeW? := ws.find? (fun w => w.byteAddr == regChunkSize s)
        if s < m then
          let some sw := slotW? | throw s!"task 0: neMatmul missing required active chunk slot {s} ({toHex (regChunkSlot s)})"
          let some ow := offW? | throw s!"task 0: neMatmul missing chunkOffset[{s}] ({toHex (regChunkOffset s)})"
          let some szw := sizeW? | throw s!"task 0: neMatmul missing chunkSize[{s}] ({toHex (regChunkSize s)})"
          let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
          let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
          let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
          let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
          let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
          if en != 1 then throw s!"task 0: neMatmul active chunk slot {s} must set enable=1"
          if slotTask.toNat != 0 then throw s!"task 0: neMatmul chunk slot {s} task={slotTask} != header taskId=0"
          if on20 != 1 || prodBit != 0 || keepLiveBit != 0 then
            throw s!"task 0: external-input neMatmul chunk slot {s} must encode 0x21 (got {toHex sw.value.toNat})"
          if sw.barSlot != some barSlotConfigZero then
            throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must use BAR slot {barSlotConfigZero} config relocation"
          if sw.recordLen != 1 then
            throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must be a single-word BAR slot {barSlotConfigZero} record (got {sw.recordLen} words)"
          let expOff := s * chunkSize
          if ow.value.toNat != expOff then throw s!"task 0: neMatmul chunkOffset[{s}]={ow.value} != expected {expOff}"
          if szw.value.toNat != chunkSize then throw s!"task 0: neMatmul chunkSize[{s}]={szw.value} != expected {chunkSize}"
          pure (.yield ())
        else
          if offW?.isSome || sizeW?.isSome then throw s!"task 0: neMatmul inactive chunk slot {s} must omit offset/size registers"
          match slotW? with
          | none => pure (.yield ())
          | some _ => throw "") = .ok () := by
    intro ws hSl hOff hSz
    have hGen : ∀ (len start : Nat), start + len ≤ 16 →
        forIn (m := Except String) (List.range' start len) () (fun s _ => do
          let slotW? := ws.find? (fun w => w.byteAddr == regChunkSlot s)
          let offW? := ws.find? (fun w => w.byteAddr == regChunkOffset s)
          let sizeW? := ws.find? (fun w => w.byteAddr == regChunkSize s)
          if s < m then
            let some sw := slotW? | throw s!"task 0: neMatmul missing required active chunk slot {s} ({toHex (regChunkSlot s)})"
            let some ow := offW? | throw s!"task 0: neMatmul missing chunkOffset[{s}] ({toHex (regChunkOffset s)})"
            let some szw := sizeW? | throw s!"task 0: neMatmul missing chunkSize[{s}] ({toHex (regChunkSize s)})"
            let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
            let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
            let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
            let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
            let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
            if en != 1 then throw s!"task 0: neMatmul active chunk slot {s} must set enable=1"
            if slotTask.toNat != 0 then throw s!"task 0: neMatmul chunk slot {s} task={slotTask} != header taskId=0"
            if on20 != 1 || prodBit != 0 || keepLiveBit != 0 then
              throw s!"task 0: external-input neMatmul chunk slot {s} must encode 0x21 (got {toHex sw.value.toNat})"
            if sw.barSlot != some barSlotConfigZero then
              throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must use BAR slot {barSlotConfigZero} config relocation"
            if sw.recordLen != 1 then
              throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must be a single-word BAR slot {barSlotConfigZero} record (got {sw.recordLen} words)"
            let expOff := s * chunkSize
            if ow.value.toNat != expOff then throw s!"task 0: neMatmul chunkOffset[{s}]={ow.value} != expected {expOff}"
            if szw.value.toNat != chunkSize then throw s!"task 0: neMatmul chunkSize[{s}]={szw.value} != expected {chunkSize}"
            pure (.yield ())
          else
            if offW?.isSome || sizeW?.isSome then throw s!"task 0: neMatmul inactive chunk slot {s} must omit offset/size registers"
            match slotW? with
            | none => pure (.yield ())
            | some _ => throw "") = .ok () := by
      intro len
      induction len with
      | zero => intro _ _; rfl
      | succ l ih =>
        intro start hB
        simp only [List.range', List.forIn_cons, hSl start (by omega), hOff start (by omega), hSz start (by omega)]
        by_cases hsm : start < m
        · have hOffN : (start * chunkSize).toUInt32.toNat = start * chunkSize :=
            c5_u32_toNat_eq _ (hChunkMulU32 start (by omega))
          simp only [hsm, ↓reduceIte, hSEEn, hSE20, hSEProd, hSEKeep, hSETask, hOffN, hChunkN,
            bind, Except.bind, pure, Except.pure, bne_self_eq_false, Bool.or_false, Bool.false_eq_true]
          exact ih (start + 1) (by omega)
        · simp only [hsm, ↓reduceIte, Option.isSome_none, Bool.or_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
          exact ih (start + 1) (by omega)
    exact hGen 16 0 (by omega)
  have hL2F : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + m * chs ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + m * chs ≤ srcStageBase) := by
    have h := hL2Fit'; dsimp only [szRes] at h; rw [hDirEq] at h; simpa using h
  have hResFitF : resStageBase + m * chs ≤ l2CapacityBytes := hL2F.2.1
  have hResRowU32 : m * chs ≤ maxU32Nat := by
    have h1 : m * chs ≤ resStageBase + m * chs := Nat.le_add_left _ _
    have h2 : l2CapacityBytes ≤ maxU32Nat := by decide
    exact Nat.le_trans h1 (Nat.le_trans hResFitF h2)
  have hResRN : (m * chs).toUInt32.toNat = m * chs := c5_u32_toNat_eq _ hResRowU32
  have hResCap : ¬ (resStageBase + m * chs > l2CapacityBytes) := Nat.not_lt.mpr hResFitF
  have hOlapF : (srcStageBase < resStageBase + m * chs ∧ resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩
    rcases hL2F.2.2 with h1 | h2
    · exact Nat.not_le_of_lt hb h1
    · exact Nat.not_le_of_lt ha h2
  have hDirLt : ¬ (min 32 nCols ≤ target.profile.directThreshold 0 shMax) := of_decide_eq_false hDirEq
  have hDynVal : (if m > 1 then m else 1) * chunkSize = m * chunkSize := by
    by_cases hm1 : m > 1
    · simp [hm1]
    · have hmEq1 : m = 1 := by omega
      simp [hmEq1]
  have hDyn : isDyn = false := hDyn0
  let pPre : Array RegWrite :=
    #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
      { byteAddr := regCin, value := k.toUInt32 },
      { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
      { byteAddr := regCout, value := m.toUInt32 },
      { byteAddr := regConvCfg, value := wConvCfg }, { byteAddr := regTH, value := wTH },
      { byteAddr := regNeCommon, value := wNeCom }, { byteAddr := regNeTile, value := wNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
      { byteAddr := regNeCfg, value := neCfgDynValue target }, { byteAddr := regNeOp, value := neOpMatmul },
      { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS }] ++
    (if isDyn then #[{ byteAddr := regKernelRoundStride, value := (m * chunkSize).toUInt32 }] else #[]) ++
    #[{ byteAddr := regSrc2Cfg, value := src2CfgValue }]
  let pPost : Array RegWrite :=
    #[{ byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
      { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
      { byteAddr := regSrc1RowStride, value := sz1.toUInt32 },
      { byteAddr := regSrc1RowBytesA, value := sz1.toUInt32 },
      { byteAddr := regSrc1RowBytesB, value := sz1.toUInt32 },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
      { byteAddr := regSrc1DmaPlaneStride, value := rowBN.toUInt32 },
      { byteAddr := regResBase, value := resStageBase.toUInt32 },
      { byteAddr := regResFmt, value := resFmtWordP1 },
      { byteAddr := regResChanStride, value := chs.toUInt32 },
      { byteAddr := regResRowStride, value := (m * chs).toUInt32 },
      { byteAddr := regResRowBytesA, value := (m * chs).toUInt32 },
      { byteAddr := regResRowBytesB, value := (m * chs).toUInt32 }] ++
    (if isDyn then #[{ byteAddr := regResDmaPlaneStride, value := rowBN.toUInt32 }] else #[]) ++
    #[{ byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]
  let bPre : Array BarRegWrite :=
    #[{ baseByteAddr := regKernelBaseLo, barSlot := aSlot, values := #[(m0 * chunkSize).toUInt32, 0] }]
  let bPost : Array BarRegWrite :=
    #[{ baseByteAddr := regSrc1BaseLo, barSlot := bSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := ySlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }]
  let tdOut : TaskDesc := {
    taskId := 0, logNE := f, eneOverride := some (f + 1), isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites := pPre ++ chunkPlain ++ pPost,
    barWrites := bPre ++ chunkBars ++ bPost,
    kernelRelocs := #[]
  }
  have hTdE : emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok tdOut := by
    have hRes := emitNeMatmulTask_ext_eval target m k nCols m0 totalM shPref shMax srcStageBase resStageBase
      scaleBits direct isDyn aSlot bSlot ySlot
      wWin wHin wConvCfg wTH wNeCom wNeTile wNeScale wKS wSrc1Cfg wResCfg wSlotExt wSlotProd wSlotOff wSrc1Dep wResDep wOut2
      hM hTotalM hK hChunk64K hN hScale rfl hKernOffU32 hSrcU32 hResU32 hChsU32 hSz1U32 (fun _ => hResRowU32) hRowBNU32 hChunkMulU32 hKernAnd hKernHi
      hWinE (by simpa using hHinE) hConvE (by simpa using hTHE) hNeComE
      (by simpa [encodeNeConvTileWord, natToU32Checked, maxU32Nat, bind, Except.bind] using hNeTileE)
      hNeCfgE hNeScaleE hKSE hSrc1CfgRaw hResCfgRaw hSlotExtE hSlotProdE hSlotOffE hSrc1DepRaw hResDepE hOut2E
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, f, stripW, chs, sz1, chunkSize, rowBN, pPre, pPost, bPre, bPost, chunkPlain, chunkBars,
      hDirEq, Bool.not_false, ↓reduceIte, List.append_toArray, List.cons_append, List.nil_append]
  suffices hVer : ∃ l2 dr sy, verifyNeMatmulTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neMatmul, engine := .ne, isNeCompute := true,
            isMultiBatch := false, liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let dPPre : Array DecodedWrite := pPre.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })
  let dPPost : Array DecodedWrite := pPost.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })
  let dBPre : Array DecodedWrite := bPre.flatMap (fun b => (Array.range b.values.size).map (fun i => { byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot, recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) }))
  let dBPost : Array DecodedWrite := bPost.flatMap (fun b => (Array.range b.values.size).map (fun i => { byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot, recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) }))
  have hWsEq : decodedWritesOfTaskDesc tdOut payloadOff = (dPPre ++ dChunkPlain ++ dPPost) ++ (dBPre ++ dChunkBars ++ dBPost) := by
    unfold decodedWritesOfTaskDesc
    dsimp only [tdOut, dPPre, dChunkPlain, dPPost, dBPre, dChunkBars, dBPost]
    rw [c5_barWrites_foldl_eq_flatMap]
    simp only [Array.map_append, Array.flatMap_append]
  have hFixNd : ((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)).Nodup := by
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    simp only [dPPre, dPPost, dBPre, dBPost, pPre, pPost, bPre, bPost, hDyn, ↓reduceIte, Bool.false_eq_true,
      Array.toList_append, Array.toList_map, Array.toList_flatMap, List.map_append,
      List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil,
      hR1, hR2, List.map_cons, List.map_nil, List.append_nil]
    decide
  have hFixOut : ∀ w ∈ (dPPre ++ dPPost ++ dBPre ++ dBPost).toList, w.byteAddr < 0x5520 ∨ 0x55e0 ≤ w.byteAddr := by
    intro w hw
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    have hAll : ((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)).all (fun a => decide (a < 0x5520 ∨ 0x55e0 ≤ a)) = true := by
      simp only [dPPre, dPPost, dBPre, dBPost, pPre, pPost, bPre, bPost, hDyn, ↓reduceIte, Bool.false_eq_true,
        Array.toList_append, Array.toList_map, Array.toList_flatMap, List.map_append,
        List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil,
        hR1, hR2, List.map_cons, List.map_nil, List.append_nil]
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hw))
  have hNoDupAll : ((decodedWritesOfTaskDesc tdOut payloadOff).toList.map (·.byteAddr)).Nodup := by
    rw [hWsEq]
    have hPerm : (((dPPre ++ dChunkPlain ++ dPPost) ++ (dBPre ++ dChunkBars ++ dBPost)).toList.map (·.byteAddr)).Perm
        (((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)) ++
         (dChunkPlain.toList.map (·.byteAddr)) ++ (dChunkBars.toList.map (·.byteAddr))) := by
      simp only [Array.toList_append, List.map_append, List.append_assoc]
      let l1 := dPPre.toList.map (·.byteAddr)
      let l2 := dChunkPlain.toList.map (·.byteAddr)
      let l3 := dPPost.toList.map (·.byteAddr)
      let l4 := dBPre.toList.map (·.byteAddr)
      let l5 := dChunkBars.toList.map (·.byteAddr)
      let l6 := dBPost.toList.map (·.byteAddr)
      change List.Perm (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6))))) (l1 ++ (l3 ++ (l4 ++ (l6 ++ (l2 ++ l5)))))
      apply List.Perm.append_left l1
      have h1 : List.Perm (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6)))) (l3 ++ (l4 ++ (l5 ++ l6)) ++ l2) := List.perm_append_comm
      have h2 : List.Perm (l3 ++ (l4 ++ (l5 ++ l6)) ++ l2) (l3 ++ (l4 ++ (l6 ++ l5)) ++ l2) := by
        apply List.Perm.append_right l2
        exact List.Perm.append_left l3 (List.Perm.append_left l4 List.perm_append_comm)
      have h3 : List.Perm (l3 ++ (l4 ++ (l6 ++ l5)) ++ l2) (l3 ++ (l4 ++ (l6 ++ (l2 ++ l5)))) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left l3 (List.Perm.append_left l4 (List.Perm.append_left l6 List.perm_append_comm))
      exact h1.trans (h2.trans h3)
    rw [hPerm.nodup_iff]
    apply c5_nodup_append_of_disj
    · apply c5_nodup_append_of_disj hFixNd hCP_nodup
      intro a ha hc
      rcases List.mem_map.mp ha with ⟨w1, hw1, rfl⟩
      rcases List.mem_map.mp hc with ⟨w2, hw2, heq⟩
      have := hFixOut w1 hw1; have := hCP_range w2 hw2; omega
    · exact hCB_nodup
    · intro a ha hb
      rcases List.mem_map.mp hb with ⟨w2, hw2, rfl⟩
      have h2 := hCB_range w2 hw2
      simp only [List.mem_append] at ha
      rcases ha with hf | hc
      · rcases List.mem_map.mp hf with ⟨w1, hw1, heq⟩; have := hFixOut w1 hw1; omega
      · rcases List.mem_map.mp hc with ⟨w1, hw1, heq⟩; have := hCP_range w1 hw1; omega
  have hNoUnmodAll : ((decodedWritesOfTaskDesc tdOut payloadOff).toList.map (·.byteAddr)).all
      (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
    rw [List.all_eq_true]
    intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    rw [hWsEq] at hw
    simp only [Array.toList_append, List.mem_append] at hw
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · have hAll : (dPPre.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        simp [dPPre, pPre, hDyn, regSrc1DmaCrop, regResDmaViewOff, regResDmaWarWait,
          regWin, regHin, regCin, regWout, regHout, regCout, regConvCfg, regTH, regNeCommon, regNeTile,
          regTargetCfg, regSrc1Cfg, regResCfg, regNeCfg, regNeOp, regNeScale, regKernelStage,
          regSrc2Cfg]
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hp)
    · have := hCP_range w hc; unfold regSrc1DmaCrop regResDmaViewOff regResDmaWarWait; simp; omega
    · have hAll : (dPPost.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        simp [dPPost, pPost, hDyn, regSrc1DmaCrop, regResDmaViewOff, regResDmaWarWait,
          regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB,
          regSrc1DmaCfg, regSrc1Fmt, regSrc1DmaPlaneStride, regResBase, regResFmt,
          regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
          regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hpo)
    · have hAll : (dBPre.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        have hFlat : dBPre.toList.map (·.byteAddr) = [regKernelBaseLo, regKernelBaseHi] := by
          dsimp only [dBPre, bPre]
          simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
            List.size_toArray, List.length_cons, List.length_nil, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
        rw [hFlat]; decide
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hb)
    · have := hCB_range w hcb; unfold regSrc1DmaCrop regResDmaViewOff regResDmaWarWait; simp; omega
    · have hAll : (dBPost.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        have hFlat : dBPost.toList.map (·.byteAddr) = [regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep] := by
          dsimp only [dBPost, bPost]
          simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
            List.size_toArray, List.length_cons, List.length_nil, hR1, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
        rw [hFlat]; decide
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hbo)
  have hFindFix : ∀ addr, (addr < 0x5520 ∨ 0x55e0 ≤ addr) →
      (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == addr) =
      ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == addr) := by
    intro addr ha
    rw [hWsEq]
    simp only [Array.find?_append, hCP_out addr (by omega), hCB_out addr (by omega), Option.or_none]
  have hFixNoneInChunk : ∀ addr, (0x5520 ≤ addr ∧ addr < 0x55e0) →
      dPPre.find? (fun w => w.byteAddr == addr) = none ∧
      dPPost.find? (fun w => w.byteAddr == addr) = none ∧
      dBPre.find? (fun w => w.byteAddr == addr) = none ∧
      dBPost.find? (fun w => w.byteAddr == addr) = none := by
    intro addr ha
    have hNoneOf : ∀ (arr : Array DecodedWrite), (∀ w ∈ arr.toList, w.byteAddr < 0x5520 ∨ 0x55e0 ≤ w.byteAddr) →
        arr.find? (fun w => w.byteAddr == addr) = none := by
      intro arr hR
      rw [← Array.find?_toList]
      cases hf : arr.toList.find? (fun w => w.byteAddr == addr) with
      | none => rfl
      | some w =>
        have hmem := List.mem_of_find?_eq_some hf
        have heq : w.byteAddr = addr := by simpa using List.find?_some hf
        have := hR w hmem; omega
    exact ⟨hNoneOf dPPre (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dPPost (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dBPre (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dBPost (fun w hw => hFixOut w (by simp [hw]))⟩
  have hFindSl : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkSlot s) =
      if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) } else none := by
    intro s hs
    have hBnd : 0x5520 ≤ regChunkSlot s ∧ regChunkSlot s < 0x5560 := by unfold regChunkSlot; omega
    have hF := hFixNoneInChunk (regChunkSlot s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCP_out (regChunkSlot s) (Or.inl hBnd.2), hCB_sl s hs, Option.none_or, Option.or_none]
  have hFindOff : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkOffset s) =
      if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) } else none := by
    intro s hs
    have hBnd : 0x5560 ≤ regChunkOffset s ∧ regChunkOffset s < 0x55a0 := by unfold regChunkOffset; omega
    have hF := hFixNoneInChunk (regChunkOffset s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCB_out (regChunkOffset s) (Or.inr hBnd.1), hCP_off s hs, Option.none_or, Option.or_none]
  have hFindSz : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkSize s) =
      if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) } else none := by
    intro s hs
    have hBnd : 0x55a0 ≤ regChunkSize s ∧ regChunkSize s < 0x55e0 := by unfold regChunkSize; omega
    have hF := hFixNoneInChunk (regChunkSize s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCB_out (regChunkSize s) (Or.inr (by omega)), hCP_sz s hs, Option.none_or, Option.or_none]
  have hChunkV := hVerifyChunkLoop (decodedWritesOfTaskDesc tdOut payloadOff) hFindSl hFindOff hFindSz
  let wsO : Array DecodedWrite := decodedWritesOfTaskDesc tdOut payloadOff
  have hWsO : wsO = decodedWritesOfTaskDesc tdOut payloadOff := rfl
  clear_value wsO
  let tMm : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tMm := by
    unfold decodedTaskOfTaskDesc; rw [hHdrEq, ← hWsO]; rfl
  have hFixLookup : ∀ addr (hOut : addr < 0x5520 ∨ 0x55e0 ≤ addr),
      tMm.writes.find? (fun w => w.byteAddr == addr) = ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == addr) :=
    fun addr hOut => by dsimp only [tMm]; rw [hWsO]; exact hFindFix addr hOut
  have hFixFlat : (dPPre ++ dPPost) ++ (dBPre ++ dBPost) =
      (pPre.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr }) ++
       pPost.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })) ++
      #[{ byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
        { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
        { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
        { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
        { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
        { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
        { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
        { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    have h1 : dBPre.toList = [
        { byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
        { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi }] := by
      dsimp only [dBPre, bPre]
      simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
        List.size_toArray, List.length_cons, List.length_nil, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
    have h2 : dBPost.toList = [
        { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
        { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
        { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
        { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
        { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
        { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
      dsimp only [dBPost, bPost]
      simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
        List.size_toArray, List.length_cons, List.length_nil, hR1, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
    exact congrArg ((dPPre ++ dPPost) ++ ·) (Array.toList_inj.mp (by rw [Array.toList_append, h1, h2]; rfl))
  have hFixList : ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).toList =
      (pPre.toList.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr }) ++
       pPost.toList.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })) ++
      [{ byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
       { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
       { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
       { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
       { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
       { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
       { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
       { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
    rw [hFixFlat]; simp only [Array.toList_append, Array.toList_map]
  have hReq : ∀ (addr : Nat) (lbl : String) (w : DecodedWrite), (addr < 0x5520 ∨ 0x55e0 ≤ addr) →
      ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).toList.find? (fun x => x.byteAddr == addr) = some w →
      (match tMm.writes.find? (fun x => x.byteAddr == addr) with | some x => pure x | none => throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite) = .ok w := by
    intro addr lbl w hOut hf; rw [hFixLookup addr hOut, ← Array.find?_toList, hf]; rfl
  have hMgt : (m > 1) ↔ isDyn = true := by simp [isDyn]
  have hM1Check : (m * 1 > 1) ↔ isDyn = true := by simp [isDyn]
  have hRoundN : (m * chunkSize).toUInt32.toNat = m * chunkSize := c5_u32_toNat_eq _ (hChunkMulU32 m (by omega))
  rw [hTaskEq]; unfold verifyNeMatmulTaskMulti; rw [hTgt, hNoReloc]
  -- 1. Header (`size == 9`)
  refine c5_bind_ok (by
    change (if (9 == 9) then _ >>= fun (r : Nat × Nat × UInt32) => pure (r.1, r.2.1, r.2.2, (none : Option Nat)) else _) = (Except.ok (0, f + 1, 0, none) : Except String _)
    refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tMm false false _ h0 h2 (taskHeaderWord4Multi target true true) h8
      totalWords (f + 1) rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
      (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) hF1N
      ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
    rfl) ?_
  -- 2. NoDup, NoUnmod, NoReloc
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok tMm.writes s!"task {tMm.taskIndex}" (by dsimp only [tMm]; rw [hWsO]; exact hNoDupAll)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok tMm.writes s!"task {tMm.taskIndex}" (by dsimp only [tMm]; rw [hWsO]; exact hNoUnmodAll)) ?_
  have hNoRelocLoop :
      forIn (m := Except String) tMm.writes () (fun w _ => do
        if (#[] : Array UInt32).contains w.payloadOffset.toUInt32 then
          throw s!"{s!"task {tMm.taskIndex}"}: neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation"
        pure (.yield ())) = .ok () := by
    rw [← Array.forIn_toList]
    generalize tMm.writes.toList = xs
    induction xs with
    | nil => rfl
    | cons w tl ih =>
      have hf : (#[] : Array UInt32).contains w.payloadOffset.toUInt32 = false := by simp
      simp only [List.forIn_cons, hf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact ih
  refine c5_bind_ok hNoRelocLoop ?_
  -- 3. Common regs
  refine c5_bind_ok (hReq regWin _ _ (by unfold regWin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regHin _ _ (by unfold regHin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regCin _ _ (by unfold regCin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regWout _ _ (by unfold regWout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regHout _ _ (by unfold regHout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regCout _ _ (by unfold regCout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regConvCfg _ _ (by unfold regConvCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regTH _ _ (by unfold regTH; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regNeCommon _ _ (by unfold regNeCommon; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regNeTile _ _ (by unfold regNeTile; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regTargetCfg _ _ (by unfold regTargetCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hWinD (c5_bind_ok hHinD (c5_bind_ok (c5_dim16_rename hWinD) (c5_bind_ok (c5_dim16_rename hHinD) (c5_bind_ok hTHD ?_))))
  refine c5_match_dim_none_ok tMm.writes regBatchN "BatchN" (by
    rw [Array.find?_toList, hFixLookup regBatchN (by unfold regBatchN; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hWinN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCinN, hCoutN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCoutN]; omega) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hKwD (c5_bind_ok hKhD (c5_bind_ok hSxD (c5_bind_ok hSyD
    (c5_bind_ok hPlD (c5_bind_ok hPtD (c5_bind_ok hHxD (c5_bind_ok hVyD ?_)))))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hNCLo2 (c5_bind_ok hNCShP (c5_bind_ok hNCShM (c5_bind_ok hNCShX (c5_bind_ok hNCF (c5_bind_ok hNCDyn ?_)))))
  refine c5_if_neg_ok (by simp [hWinN]; split <;> rfl) ?_
  refine c5_if_neg_ok (by simp [hCoutN, isDyn]; split <;> rfl) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg (c5_bind_ok hNTFat (c5_bind_ok hNTWu ?_))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hFN]; omega) ?_
  refine c5_if_neg_ok (by simp [hFN, hCoutN]; exact hFSpec.2) ?_
  refine c5_if_neg_ok (by
    change ¬ (((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat < 8 || (128 : Nat) <<< 0 >>> shPref.toUInt32.toNat > 256) = true)
    simp only [hShPN]; dsimp only [stripW] at hStripB; simp; omega) ?_
  refine c5_if_neg_ok (by
    change ¬ (shMax.toUInt32.toNat < coverMin nCols.toUInt32.toNat ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 0)
    simp only [hWinN, hShPN, hShXN]; exact Nat.not_lt.mpr hCover) ?_
  -- 4. neCfg, neOp, neScale
  refine c5_bind_ok (hReq regNeCfg _ _ (by unfold regNeCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hNeCfgD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (hReq regNeOp _ _ (by unfold regNeOp; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (hReq regNeScale _ _ (by unfold regNeScale; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hNeScaleD ?_
  refine c5_if_neg_ok (by simp [hScaleNotInf]) ?_
  -- 5. kernelStage
  refine c5_bind_ok (hReq regKernelStage _ _ (by unfold regKernelStage; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hKSD.1 (c5_bind_ok hKSD.2.1 (c5_bind_ok hKSD.2.2.1 (c5_bind_ok hKSD.2.2.2.1 (c5_bind_ok hKSD.2.2.2.2.1 (c5_bind_ok hKSD.2.2.2.2.2 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [tMm]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hCoutN, isDyn]) ?_
  -- 6. kernelBase
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regKernelBaseLo regKernelBaseHi _ _ _ _ _ aSlot (.surface surfA)
    (by rw [hFixLookup regKernelBaseLo (by unfold regKernelBaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regKernelBaseHi (by unfold regKernelBaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarA) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : Nat) <<< 32 ||| (m0 * chunkSize).toUInt32.toNat) % 64 != 0) = true; simp [hKernOff64]) ?_
  refine c5_if_neg_ok (by rw [hADir]; decide) ?_
  -- 7. chunkSize, kernelBatchStride, kernelRoundStride, bar0, chunkLoop, kEnd
  refine c5_if_neg_ok (by
    change ¬ ((alignUp (2 * k.toUInt32.toNat) 64 == 0 || decide (alignUp (2 * k.toUInt32.toNat) 64 > 65536)) = true)
    simp only [hCinN, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    dsimp only [chunkSize, matmulChunkSize, dmaLineBytes] at hChunkPos hChunk64K
    unfold maxKernelChunkBytes at hChunk64K; omega) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok _ _ _ _ (by
    rw [List.all_eq_true]; intro a ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (by
      intro hm
      have ⟨w, hw, hwa⟩ : ∃ w ∈ tMm.writes.toList, w.byteAddr = regKernelBatchStride := by simpa using hm
      have hf := hFixLookup regKernelBatchStride (by unfold regKernelBatchStride; omega)
      have hR : ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == regKernelBatchStride) = none := by
        rw [← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
      rw [hR] at hf
      have hNone : tMm.writes.find? (fun w => w.byteAddr == regKernelBatchStride) = none := hf
      rw [← Array.find?_toList] at hNone
      have := List.find?_eq_none.mp hNone w hw; simp [hwa] at this))) ?_
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by rw [hCoutN]; intro hT; exact absurd hT (by rw [hDyn0]; decide)) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok _ _ _ _ (by
    rw [List.all_eq_true]; intro a ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (by
      intro hm
      have ⟨w, hw, hwa⟩ : ∃ w ∈ tMm.writes.toList, w.byteAddr = regKernelRoundStride := by simpa using hm
      have hf := hFixLookup regKernelRoundStride (by unfold regKernelRoundStride; omega)
      have hR : ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == regKernelRoundStride) = none := by
        rw [← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
      rw [hR] at hf
      have hNone : tMm.writes.find? (fun w => w.byteAddr == regKernelRoundStride) = none := hf
      rw [← Array.find?_toList] at hNone
      have := List.find?_eq_none.mp hNone w hw; simp [hwa] at this))) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply c5_forIn_range'_unit_ok
    intro s _ hs
    dsimp +zetaHave only [tMm]
    have hSlS := hFindSl s hs; have hOffS := hFindOff s hs; have hSzS := hFindSz s hs
    rw [← hWsO] at hSlS hOffS hSzS
    by_cases hsm : s < m
    · simp only [hsm, ↓reduceIte] at hSlS hOffS hSzS
      have hOffN : (s * chunkSize).toUInt32.toNat = s * chunkSize :=
        c5_u32_toNat_eq _ (hChunkMulU32 s (by omega))
      refine c5_if_pos_ok (by rw [hCoutN]; exact hsm) ?_
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hSlS)
      rename_i sw hSl; have hSwEq := Option.some.inj (hSl.symm.trans hSlS); subst hSwEq
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hOffS)
      rename_i ow hOff; have hOwEq := Option.some.inj (hOff.symm.trans hOffS); subst hOwEq
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hSzS)
      rename_i szw hSz; have hSzwEq := Option.some.inj (hSz.symm.trans hSzS); subst hSzwEq
      refine c5_bind_ok hSEEn (c5_bind_ok hSE20 (c5_bind_ok hSEProd (c5_bind_ok hSEKeep (c5_bind_ok hSETask ?_))))
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_pos_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by
        change ¬ ((s * chunkSize).toUInt32.toNat != s * alignUp (2 * k.toUInt32.toNat) 64) = true
        rw [hOffN, hCinN]; simp [chunkSize, matmulChunkSize, dmaLineBytes]) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat != alignUp (2 * k.toUInt32.toNat) 64) = true
        rw [hChunkN, hCinN]; simp [chunkSize, matmulChunkSize, dmaLineBytes]) ?_
      rfl
    · simp only [hsm, ↓reduceIte] at hSlS hOffS hSzS
      refine c5_if_neg_ok (by rw [hCoutN]; exact hsm) ?_
      have hOffN : (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = false := by rw [hOffS]; rfl
      have hSzN : (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome = false := by rw [hSzS]; rfl
      refine c5_if_neg_ok (by
        change ¬ ((wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome ||
                  (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome) = true
        simp [hOffN, hSzN]) ?_
      split
      · refine c5_if_neg_ok (by decide) ?_; rfl
      · rename_i sw hSome; exact absurd (hSome.symm.trans hSlS) (by simp)) ?_
  refine c5_if_neg_ok (by
    change ¬ (m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64 == 0 ||
      decide ((((0 : UInt32).toNat <<< 32 ||| (m0 * chunkSize).toUInt32.toNat) +
        (if 1 > 1 then (1 - 1) * (m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64) else 0)) +
        m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64 > min surfA.span.toNat surfA.sect.size.toNat)) = true
    rw [hKernBN, hCoutN, hCinN]
    simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
      show ¬ (1 > 1) by omega, ↓reduceIte, Nat.add_zero, chunkSize, matmulChunkSize, dmaLineBytes]
    have hNZ : m * alignUp (2 * k) 64 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hChunkPos)
    have hCap' : ¬ (m0 * alignUp (2 * k) 64 + m * alignUp (2 * k) 64 > min surfA.span.toNat surfA.sect.size.toNat) := hACapNot
    simp [hNZ, hCap']) ?_
  -- 8. Port configs
  refine c5_bind_ok (hReq regSrc1Cfg _ _ (by unfold regSrc1Cfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (hReq regSrc2Cfg _ _ (by unfold regSrc2Cfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (hReq regResCfg _ _ (by unfold regResCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg false _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  -- 9. Resolve DMA targets
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ bSlot (.surface surfB)
    (by rw [hFixLookup regSrc1BaseLo (by unfold regSrc1BaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regSrc1BaseHi (by unfold regSrc1BaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarB) ?_
  refine c5_if_neg_ok (by rw [hBDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hBH, hBW, hWinN]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regResBaseLo regResBaseHi _ _ _ _ _ ySlot (.surface surfY)
    (by rw [hFixLookup regResBaseLo (by unfold regResBaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regResBaseHi (by unfold regResBaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarY) ?_
  refine c5_if_neg_ok (by rw [hYDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hYH, hYW, hWinN]) ?_
  refine c5_bind_ok rfl ?_
  -- 10. L2 staging (non-direct: resChanStride, resRowStride, resRowBytesA/B checked)
  refine c5_bind_ok (hReq regSrc1Base _ _ (by unfold regSrc1Base; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1ChanStride _ _ (by unfold regSrc1ChanStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowStride _ _ (by unfold regSrc1RowStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowBytesA _ _ (by unfold regSrc1RowBytesA; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowBytesB _ _ (by unfold regSrc1RowBytesB; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) = true
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ (sz1.toUInt32.toNat < k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      (sz1.toUInt32.toNat - k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true
    rw [hSz1N, hCinN, hWinN, hShPN]; simp [sz1, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ (sz1.toUInt32.toNat != k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      sz1.toUInt32.toNat != k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) = true
    rw [hSz1N, hCinN, hWinN, hShPN]; simp [sz1, chs, stripW]) ?_
  refine c5_bind_ok (hReq regResBase _ _ (by unfold regResBase; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (false != decide (min 32 nCols.toUInt32.toNat ≤ target.profile.directThreshold 0 shMax.toUInt32.toNat)) = true
    rw [hWinN, hShXN]; simp [hDirLt]) ?_
  refine c5_bind_ok (hReq regResChanStride _ _ (by unfold regResChanStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowStride _ _ (by unfold regResRowStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowBytesA _ _ (by unfold regResRowBytesA; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowBytesB _ _ (by unfold regResRowBytesB; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) = true
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((m * chs).toUInt32.toNat < m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      ((m * chs).toUInt32.toNat - m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((m * chs).toUInt32.toNat != m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      (m * chs).toUInt32.toNat != m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) = true
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hSz1N]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hSz1N]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hResRN]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hM.1 hChsPos))
    (by simp only [hResBN, hResRN]; exact Nat.not_lt.mp hResCap) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hSz1N, hResRN]; exact Or.elim hL2F.2.2 (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega)))) ?_
  -- 11. DMA deps, formats, strides, bounds
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info tMm.writes regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tMm.taskIndex}"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0
    (by rw [hFixLookup regSrc1Dep (by unfold regSrc1Dep; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl hSDCode hSDTask hSDDist hSDK
    (by rw [hFixLookup regSrc1DmaCfg (by unfold regSrc1DmaCfg; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl) ?_
  refine c5_bind_ok (hReq regSrc1Fmt _ _ (by unfold regSrc1Fmt; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) % 64 != 0) = true; decide) ?_
  have hS1RowNone : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = none := by
    rw [hFixLookup regSrc1DmaRowStride (by unfold regSrc1DmaRowStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  dsimp -zeta -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpS1Row
  split
  · rename_i wr hEq; exact absurd (hEq.symm.trans hS1RowNone) (by simp)
  dsimp -zeta -zetaHave only [jpS1Row]; clear jpS1Row
  have hS1PlaneSome : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) =
      some { byteAddr := regSrc1DmaPlaneStride, value := rowBN.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride } := by
    rw [hFixLookup regSrc1DmaPlaneStride (by unfold regSrc1DmaPlaneStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpS1Pl
  split
  case h_2 => rename_i hEq; exact absurd (hEq.symm.trans hS1PlaneSome) (by simp)
  rename_i wp hEq
  have hWpEq := Option.some.inj (hEq.symm.trans hS1PlaneSome); subst hWpEq
  refine c5_if_neg_ok (by
    change ¬ (rowBN.toUInt32.toNat < alignUp (2 * nCols.toUInt32.toNat) 64 || rowBN.toUInt32.toNat % 64 != 0) = true
    simp [hRowBNN, hWinN, hRowBN64, rowBN]) ?_
  dsimp -zeta -zetaHave only [jpS1Pl]; clear jpS1Pl
  refine c5_bind_ok rfl ?_
  have hS1NNone : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaNStride) = none := by
    rw [hFixLookup regSrc1DmaNStride (by unfold regSrc1DmaNStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpS1N
  split
  · rename_i wn hEq; exact absurd (hEq.symm.trans hS1NNone) (by simp)
  refine c5_if_neg_ok (by decide) ?_
  dsimp -zeta -zetaHave only [jpS1N]; clear jpS1N
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by
    change ¬ ((((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) +
      ((1 - 1) * (k.toUInt32.toNat * rowBN.toUInt32.toNat) +
        (k.toUInt32.toNat - 1) * rowBN.toUInt32.toNat + alignUp (2 * nCols.toUInt32.toNat) 64)) >
      min surfB.span.toNat surfB.sect.size.toNat)
    simp [hCinN, hWinN, hRowBNN, hBExtEq, rowBN, hBCapNot]) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (hReq regResDep _ _ (by unfold regResDep; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (hReq regResFmt _ _ (by unfold regResFmt; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) % 64 != 0) = true; decide) ?_
  have hResRowNone : tMm.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = none := by
    rw [hFixLookup regResDmaRowStride (by unfold regResDmaRowStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  dsimp -zeta -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpResRow
  split
  · rename_i wr hEq; exact absurd (hEq.symm.trans hResRowNone) (by simp)
  dsimp -zeta -zetaHave only [jpResRow]; clear jpResRow
  have hResPlaneNone : tMm.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = none := by
    rw [hFixLookup regResDmaPlaneStride (by unfold regResDmaPlaneStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpResPl
  split
  · rename_i wp hEq; exact absurd (hEq.symm.trans hResPlaneNone) (by simp)
  refine c5_if_neg_ok (by simp [hCoutN, hMgt, hDyn]) ?_
  dsimp -zeta -zetaHave only [jpResPl]; clear jpResPl
  refine c5_bind_ok rfl ?_
  have hResNNone : tMm.writes.find? (fun w => w.byteAddr == regResDmaNStride) = none := by
    rw [hFixLookup regResDmaNStride (by unfold regResDmaNStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpResN
  split
  · rename_i wn hEq; exact absurd (hEq.symm.trans hResNNone) (by simp)
  refine c5_if_neg_ok (by decide) ?_
  dsimp -zeta -zetaHave only [jpResN]; clear jpResN
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by
    change ¬ ((((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) +
      ((if 1 > 1 then (1 - 1) * (m.toUInt32.toNat * alignUp (2 * nCols.toUInt32.toNat) 64) else 0) +
        (m.toUInt32.toNat - 1) * alignUp (2 * nCols.toUInt32.toNat) 64 + alignUp (2 * nCols.toUInt32.toNat) 64)) >
      min surfY.span.toNat surfY.sect.size.toNat)
    simp [hCoutN, hWinN, hYExtEq, rowBN, hYCapNot]) ?_
  -- Intra-task scratch overlap loop (all 3 accesses are `.surface`, never `.scratch`!)
  refine c5_bind_ok (by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Array.size_push, Array.size_empty,
      show ([:0 + 1 + 1 + 1]).size = 3 from rfl, List.range', List.forIn_cons, List.forIn_nil,
      show ([1 : 0 + 1 + 1 + 1]).size = 2 from rfl, show ([2 : 0 + 1 + 1 + 1]).size = 1 from rfl,
      show ([3 : 0 + 1 + 1 + 1]).size = 0 from rfl,
      bind, Except.bind, pure, Except.pure]; rfl) ?_
  -- 12. Output stage, allowlist, barAllowed
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok tMm.writes s!"task {tMm.taskIndex}"
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 }
    (by rw [hFixLookup regOut0 (by unfold regOut0; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut1 (by unfold regOut1; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut2 (by unfold regOut2; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    hOut2F hOut2T
    (by rw [hFixLookup regOut3 (by unfold regOut3; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut4 (by unfold regOut4; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut5 (by unfold regOut5; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl) ?_
  dsimp +zetaHave only [tMm]
  simp only [hCoutN, hM1Check, hDyn, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
    show ¬ (1 > 1) by omega, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  refine c5_bind_ok (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact c5_matmul_allowedLoop_except wsO m _) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok _ _ _ (by
    rw [List.all_eq_true]; intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    rw [hWsO, hWsEq] at hw; simp only [Array.toList_append, List.mem_append] at hw
    apply List.contains_iff_mem.mpr
    let baseAllowed : Array Nat :=
      #[regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regConvCfg, regTH, regNeCommon, regNeTile,
         regTargetCfg, regSrc1Cfg, regSrc1Base, regResCfg, regResBase, regNeCfg, regNeOp, regNeScale,
         regKernelStage, regKernelBaseLo, regKernelBaseHi].push regSrc2Cfg ++
       #[regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg,
         regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1DmaNStride, regSrc1Fmt] ++
       #[regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResDmaNStride, regResFmt] ++
       #[regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB] ++
       #[regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
    have hMem := c5_matmul_allowedLoop_mem wsO m hM.2 baseAllowed
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · apply hMem.1
      have hSub : (dPPre.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dPPre, pPre, baseAllowed, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, Array.toList_push, Array.toList_map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hp))
    · obtain ⟨_, s, hsm, hEq⟩ := c5_matmul_chunkPlain_mem m chunkSize payloadOff w hc
      rcases hEq with h1 | h2
      · rw [h1]; exact (hMem.2 s hsm).2.1
      · rw [h2]; exact (hMem.2 s hsm).2.2
    · apply hMem.1
      have hSub : (dPPost.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dPPost, pPost, baseAllowed, hDyn, ↓reduceIte, Bool.false_eq_true, Array.toList_append, Array.toList_push, Array.toList_map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hpo))
    · apply hMem.1
      have hR2 : Array.range 2 = #[0, 1] := rfl
      have hSub : (dBPre.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dBPre, bPre, baseAllowed, Array.toList_flatMap, Array.toList_map, Array.toList_append, Array.toList_push,
          List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR2,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hb))
    · obtain ⟨s, hsm, hEq⟩ := c5_matmul_chunkBars_mem m wSlotExt payloadOff w hcb
      rw [hEq]; exact (hMem.2 s hsm).1
    · apply hMem.1
      have hR1 : Array.range 1 = #[0] := rfl
      have hR2 : Array.range 2 = #[0, 1] := rfl
      have hSub : (dBPost.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dBPost, bPost, baseAllowed, Array.toList_flatMap, Array.toList_map, Array.toList_append, Array.toList_push,
          List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR1, hR2,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hbo)))) ?_
  refine c5_bind_ok (by
    have hSzM : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hSzM]
    exact c5_forIn_except_pure (List.range' 0 m) _ (fun s (r : Array Nat) => r.push (regChunkSlot s))) ?_
  refine c5_bind_ok (by
    have hBarM := c5_matmul_barAllowedLoop_mem m
      (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep])
    apply c5_forIn_array_unit_ok
    intro w hw
    rw [hWsO, hWsEq] at hw; simp only [Array.toList_append, List.mem_append] at hw
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · rw [Array.toList_map, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl
    · have hN := (c5_matmul_chunkPlain_mem m chunkSize payloadOff w hc).1; simp [hN, pure, Except.pure]
    · rw [Array.toList_map, List.mem_map] at hpo; rcases hpo with ⟨_, _, rfl⟩; rfl
    · have hIn : w.byteAddr ∈ (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList := by
        have hR2 : Array.range 2 = #[0, 1] := rfl
        have hSub : (dBPre.toList.map (·.byteAddr)).all (fun x => (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList.contains x) = true := by
          simp only [dBPre, bPre, Array.toList_flatMap, Array.toList_map, Array.toList_append, List.flatMap_cons,
            List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR2,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hb))
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hBarM.1 _ hIn))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · obtain ⟨s, hsm, hEq⟩ := c5_matmul_chunkBars_mem m wSlotExt payloadOff w hcb
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hEq ▸ hBarM.2 s hsm))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hIn : w.byteAddr ∈ (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList := by
        have hR1 : Array.range 1 = #[0] := rfl
        have hR2 : Array.range 2 = #[0, 1] := rfl
        have hSub : (dBPost.toList.map (·.byteAddr)).all (fun x => (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList.contains x) = true := by
          simp only [dBPost, bPost, Array.toList_flatMap, Array.toList_map, Array.toList_append, List.flatMap_cons,
            List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR1, hR2,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hbo))
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hBarM.1 _ hIn))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
  rfl



set_option maxHeartbeats 800000 in
private theorem emitNeMatmulTask_verifyNeMatmulTaskMulti_staged_dyn
    (target : Target) (m k nCols m0 totalM shPref shMax srcStageBase resStageBase totalWords : Nat)
    (scaleBits : UInt16)
    (aSlot bSlot ySlot : UInt8)
    (surfA surfB surfY : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hNoReloc : info.relocPatchOffsets = #[])
    (hM : 1 ≤ m ∧ m ≤ 16) (hTotalM : m ≤ totalM)
    (hK : 2 ≤ k ∧ k ≤ 65535) (hChunk64K : matmulChunkSize k ≤ maxKernelChunkBytes)
    (hN : 1 ≤ nCols ∧ nCols ≤ 65535)
    (hScale : f16IsFinite scaleBits = true)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hCover : coverMin nCols ((128 : Nat) >>> shPref) 0 ≤ shMax)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hKernOffU32 : m0 * matmulChunkSize k ≤ maxU32Nat)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarA : resolveBarTarget info aSlot = .ok (.surface surfA))
    (hBarB : resolveBarTarget info bSlot = .ok (.surface surfB))
    (hBarY : resolveBarTarget info ySlot = .ok (.surface surfY))
    (hADir : surfA.direction = .input)
    (hACap : m0 * matmulChunkSize k + m * matmulChunkSize k ≤ min surfA.span.toNat surfA.sect.size.toNat)
    (hBDir : surfB.direction = .input) (hBH : surfB.height.toNat = 1) (hBW : surfB.width.toNat = nCols)
    (hBCap : k * alignUp (2 * nCols) 64 ≤ min surfB.span.toNat surfB.sect.size.toNat)
    (hYDir : surfY.direction = .output) (hYH : surfY.height.toNat = 1) (hYW : surfY.width.toNat = nCols)
    (hYCap : m * alignUp (2 * nCols) 64 ≤ min surfY.span.toNat surfY.sect.size.toNat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let f := ceilLog2 m
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp nCols 8) (max stripW 32)
      let sz1 := k * chs
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 nCols
      let szRes := if direct then ((1 : Nat) <<< f) * 512 else m * chs
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols) = false)
    (hDyn0 : decide (m * 1 > 1) = true) :
    let f := ceilLog2 m
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols)
    let mmPlan : MatmulTaskPlan := {
      tiling := { logNE := f, f := f, fat := 0, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := 1 },
      direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let shA : Shape4D := { n := 1, c := totalM, h := 1, w := k }
    let shB : Shape4D := { n := 1, c := k, h := 1, w := nCols }
    let shY : Shape4D := { n := 1, c := m, h := 1, w := nCols }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "matmul", logicalId := "matmul", opKind := "neMatmul",
        engine := .ne, isNeCompute := true,
        op := .neMatmul 1 m k nCols false false scaleBits m0 totalM,
        tilePlan := .neMatmul mmPlan, inputs := #[0, 1], output := 2, outShape := shY
      },
      src1Storage := .surface 1 .input bSlot 0 {} shB,
      src2Storage? := none,
      resStorage := .surface 2 .output ySlot 0 {} shY,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      kernStorage? := some (.surface 0 .input aSlot 0 {} shA)
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (f + 1) true true 0 none none = .ok hdr ∧
      verifyNeMatmulTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neMatmul ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  intro f direct mmPlan shA shB shY pt sync
  have hDirEq : direct = false := hDirEq0
  let stripW := (128 : Nat) >>> shPref
  let chs := 2 * min (alignUp nCols 8) (max stripW 32)
  let sz1 := k * chs
  let szRes := if direct then ((1 : Nat) <<< f) * 512 else m * chs
  let chunkSize := matmulChunkSize k
  let rowBN := alignUp (2 * nCols) 64
  have hFSpec := neMatmul_m_slice_f_sound m hM.1 hM.2
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds 0 shPref (by omega) (by omega)
  have hChsPos : chs > 0 := by dsimp only [chs]; have := c5_alignUp_8_ge nCols; omega
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hChsPos
  have hDirResPos : ((1 : Nat) <<< f) * 512 > 0 := by
    have hpow : 0 < (1 : Nat) <<< f := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [f, direct, stripW, chs, sz1, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hSz1U32 : sz1 ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hChsU32 : chs ≤ maxU32Nat := by
    have : chs ≤ sz1 := Nat.le_mul_of_pos_left chs (by omega); omega
  have hChunkPos : chunkSize > 0 := by
    dsimp only [chunkSize, matmulChunkSize, dmaLineBytes]; have := c5_alignUp_64_ge (2 * k); omega
  have hChunkU32 : chunkSize ≤ maxU32Nat := by unfold maxU32Nat maxKernelChunkBytes at *; omega
  have hChunkMulU32 : ∀ s, s ≤ 16 → s * chunkSize ≤ maxU32Nat := by
    intro s hs; unfold maxU32Nat maxKernelChunkBytes at *
    have hle : s * chunkSize ≤ 16 * 65536 := Nat.mul_le_mul hs hChunk64K; omega
  have hRowBNGe : 2 * nCols ≤ rowBN := c5_alignUp_64_ge (2 * nCols)
  have hRowBN64 : rowBN % 64 = 0 := c5_alignUp_64_dvd (2 * nCols)
  have hRowBNU32 : rowBN ≤ maxU32Nat := by
    dsimp only [rowBN]; unfold alignUp
    simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    unfold maxU32Nat; split <;> omega
  have hKernOff64 : (m0 * chunkSize) % 64 = 0 := (neMatmul_kernel_offset_aligned_64 m0 k).2
  have hKernAnd : ((m0 * chunkSize) &&& 0xffffffff) = m0 * chunkSize := by
    have : m0 * chunkSize < 2 ^ 32 := by dsimp only [chunkSize] at hKernOffU32 ⊢; unfold maxU32Nat at hKernOffU32; omega
    have hm : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  have hKernHi : (m0 * chunkSize) >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; dsimp only [chunkSize] at hKernOffU32 ⊢; unfold maxU32Nat at hKernOffU32; exact Nat.div_eq_of_lt (by omega)
  have hScaleNotInf : (scaleBits.toUInt32 &&& 0x7c00) ≠ 0x7c00 := by
    unfold f16IsFinite at hScale
    intro heq
    have h1 : (scaleBits &&& 0x7c00) = 0x7c00 := by
      apply UInt16.toNat_inj.mp
      have := congrArg UInt32.toNat heq
      simpa [UInt32.toNat_and, UInt16.toNat_and] using this
    simp [h1] at hScale
  -- Encode all register words
  let isDyn : Bool := decide (m * 1 > 1)
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" nCols (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" 1 (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" 1 (by omega)
  obtain ⟨⟨wConvCfg, hConvE, hKwD, hKhD, hSxD, hSyD, hPlD, hPtD, hHxD, hVyD⟩, hNeCfgD,
    ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩⟩ := neMatmul_static_regs_sound target
  have hNeCfgE : encodeWord (neMatmulCfgLayout target) #[("dynKern", 1)] = .ok (neCfgDynValue target) := by
    cases target <;> rfl
  obtain ⟨wNeCom, hNeComE, hNCLo2, hNCShP, hNCShM, hNCShX, hNCF, hNCDyn⟩ :=
    encodeMatmulCommonWord_verifier_sound nCols shPref shMax f isDyn hSh.1 hSh.2 hFSpec.1
  obtain ⟨wNeScale, hNeScaleE, hNeScaleD⟩ := c5_neScale_u16_roundTrip scaleBits
  have hKSE := encodeMatmulKernelStageWord_verifier_sound target true isDyn 0 (by omega)
  let wKS : UInt32 := ((((((0 : UInt32) ||| ((0 : UInt32) <<< (5 : UInt32))) ||| ((1 : UInt32) <<< (6 : UInt32))) |||
    ((if true then (1 : UInt32) else (0 : UInt32)) <<< (7 : UInt32))) ||| ((1 : UInt32) <<< (9 : UInt32))) |||
    ((if target.profile.dynKernelStageBit && isDyn then (1 : UInt32) else (0 : UInt32)) <<< (10 : UInt32))) |||
    ((0 + 1 : Nat).toUInt32 <<< (16 : UInt32))
  have hKSD :
      decodeFieldChecked kernelStageDynLayout wKS "sparse" = .ok 0 ∧
      decodeFieldChecked kernelStageDynLayout wKS "kernEn" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "isLast" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "kernCfg" = .ok 1 ∧
      decodeFieldChecked kernelStageDynLayout wKS "h17Dyn" = .ok (if target.profile.dynKernelStageBit && isDyn then 1 else 0) ∧
      decodeFieldChecked kernelStageDynLayout wKS "stage" = .ok 1 := by
    dsimp only [wKS]; cases target <;> cases isDyn <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wSlotExt, hSlotExtE, hSEEn, hSE20, hSEProd, hSEKeep, hSETask⟩ := c5_chunkSlotDyn_ext_roundTrip
  have hSlotProdE : ∃ w, encodeWord chunkSlotDynLayout #[
      ("enable", 1), ("on20", 0), ("produced", 1), ("keepLive", 0), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotProd, hSlotProdE⟩ := hSlotProdE
  have hSlotOffE : ∃ w, encodeWord chunkSlotDynLayout #[
      ("enable", 0), ("on20", 1), ("produced", 0), ("keepLive", 0), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotOff, hSlotOffE⟩ := hSlotOffE
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords (f + 1) true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  -- Raw `encodeWord` forms used directly by `buildMatmulTaskMulti`
  have hSrc1CfgRaw : encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeDma), ("handoffNe", 0), ("handoffPe", 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wSrc1Cfg := by
    simpa [encodeSrcPortCfgMulti] using hSrc1CfgE
  have hResCfgRaw : encodeWord resCfgMultiLayout #[
      ("mode", portModeDma), ("direct", if direct then 1 else 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wResCfg := by
    simpa [encodeResPortCfgMulti] using hResCfgE
  have hSrc1DepRaw : encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 0), ("depDist", 0), ("depKind", 0)] = .ok wSrc1Dep := by
    simpa [encodeSrcDepMulti, natToU32Checked, maxU32Nat, bind, Except.bind] using hSrc1DepE
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h1U : (1 : Nat).toUInt32 = 1 := rfl
  -- Conversions
  have hWinN : nCols.toUInt32.toNat = nCols := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : k.toUInt32.toNat = k := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCoutN : m.toUInt32.toNat = m := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFN : f.toUInt32.toNat = f := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hF1N : (f + 1).toUInt32.toNat = f + 1 := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hChsN : chs.toUInt32.toNat = chs := c5_u32_toNat_eq _ hChsU32
  have hSz1N : sz1.toUInt32.toNat = sz1 := c5_u32_toNat_eq _ hSz1U32
  have hChunkN : chunkSize.toUInt32.toNat = chunkSize := c5_u32_toNat_eq _ hChunkU32
  have hKernBN : (m0 * chunkSize).toUInt32.toNat = m0 * chunkSize := c5_u32_toNat_eq _ hKernOffU32
  have hRowBNN : rowBN.toUInt32.toNat = rowBN := c5_u32_toNat_eq _ hRowBNU32
  have hBExtEq : (k - 1) * rowBN + rowBN = k * rowBN := by cases hk : k with | zero => omega | succ k' => simp [Nat.succ_mul]
  have hYExtEq : (m - 1) * rowBN + rowBN = m * rowBN := by cases hm : m with | zero => omega | succ m' => simp [Nat.succ_mul]
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have hACapNot : ¬ (m0 * chunkSize + m * chunkSize > min surfA.span.toNat surfA.sect.size.toNat) := by
    dsimp only [chunkSize] at hACap ⊢; omega
  have hBCapNot : ¬ (k * rowBN > min surfB.span.toNat surfB.sect.size.toNat) := by
    dsimp only [rowBN] at hBCap ⊢; omega
  have hYCapNot : ¬ (m * rowBN > min surfY.span.toNat surfY.sect.size.toNat) := by
    dsimp only [rowBN] at hYCap ⊢; omega
  -- Helper lemmas for the `for s in [:16]` chunk loop with ANY symbolic `1 ≤ m ≤ 16`!
  let chunkPlain : Array RegWrite :=
    (List.range' 0 16).foldl (fun acc s =>
      if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                             { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
      else acc) #[]
  let chunkBars : Array BarRegWrite :=
    (List.range' 0 16).foldl (fun acc s =>
      if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
      else acc) #[]
  let chunkStep : Nat → Array RegWrite × Array BarRegWrite → Except String (ForInStep (Array RegWrite × Array BarRegWrite)) :=
    fun s (p, b) => do
      let mut p := p; let mut b := b
      if s < min 16 m then
        b := b.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        p := p ++ #[{ byteAddr := regChunkOffset s, value := ← natToU32Checked (s * chunkSize) s!"chunkOffset[{s}]" },
                    { byteAddr := regChunkSize s, value := ← natToU32Checked chunkSize s!"chunkSize[{s}]" }]
      pure (.yield (p, b))
  have hChunkStep : ∀ s, s < 16 → ∀ (p0 accP : Array RegWrite) (b0 accB : Array BarRegWrite),
      chunkStep s (p0 ++ accP, b0 ++ accB) =
      if s < m then
        .ok (.yield (p0 ++ (accP ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                                      { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]),
                     b0 ++ accB.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }))
      else .ok (.yield (p0 ++ accP, b0 ++ accB)) := by
    intro s hs p0 accP b0 accB
    have hMin : min 16 m = m := Nat.min_eq_right hM.2
    dsimp only [chunkStep]; rw [hMin]
    by_cases hsm : s < m
    · simp only [hsm, ↓reduceIte,
        c5_natToU32Checked_ok (s * chunkSize) _ (hChunkMulU32 s (by omega)),
        c5_natToU32Checked_ok chunkSize _ hChunkU32, bind, Except.bind, pure, Except.pure,
        Array.append_assoc]
      congr 2; rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]
    · simp only [hsm, ↓reduceIte, pure, Except.pure]
  have hChunkLoop : ∀ (p0 : Array RegWrite) (b0 : Array BarRegWrite),
      forIn (m := Except String) (List.range' 0 16) (p0, b0) chunkStep = .ok (p0 ++ chunkPlain, b0 ++ chunkBars) := by
    have hGen : ∀ (len start : Nat) (hBound : start + len ≤ 16) (p0 accP : Array RegWrite) (b0 accB : Array BarRegWrite),
        forIn (m := Except String) (List.range' start len) (p0 ++ accP, b0 ++ accB) chunkStep =
        .ok (p0 ++ (List.range' start len).foldl (fun acc s =>
              if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                                     { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
              else acc) accP,
             b0 ++ (List.range' start len).foldl (fun acc s =>
              if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
              else acc) accB) := by
      intro len
      induction len with
      | zero => intro _ _ _ _ _ _; rfl
      | succ l ih =>
        intro start hB p0 accP b0 accB
        simp only [List.range', List.forIn_cons, List.foldl_cons, hChunkStep start (by omega)]
        by_cases hsm : start < m
        · simp only [hsm, ↓reduceIte, bind, Except.bind]
          exact ih (start + 1) (by omega) p0 _ b0 _
        · simp only [hsm, ↓reduceIte, bind, Except.bind]
          exact ih (start + 1) (by omega) p0 accP b0 accB
    intro p0 b0
    simpa [chunkPlain, chunkBars] using hGen 16 0 (by omega) p0 #[] b0 #[]
  -- Symbolic 4-branch proof: `(m = 1 ∨ 2 ≤ m ≤ 16) × (direct = true ∨ false)`!
  -- Uses `c5_matmul_chunkPlain_props` and `c5_matmul_chunkBars_props` for all `1 ≤ m ≤ 16`.
  have hChunkPlainP := c5_matmul_chunkPlain_props m chunkSize payloadOff hM.2
  have hChunkBarsP := c5_matmul_chunkBars_props m wSlotExt payloadOff hM.2
  let dChunkPlain : Array DecodedWrite := chunkPlain.map (fun w => {
    byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
  })
  let dChunkBars : Array DecodedWrite := chunkBars.flatMap (fun b =>
    (Array.range b.values.size).map (fun i => {
      byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
      recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i)
    }))
  have hCP_range : ∀ w ∈ dChunkPlain.toList, 0x5560 ≤ w.byteAddr ∧ w.byteAddr < 0x55e0 := hChunkPlainP.1
  have hCP_nodup : (dChunkPlain.toList.map (·.byteAddr)).Nodup := hChunkPlainP.2.1
  have hCP_out : ∀ addr, (addr < 0x5560 ∨ 0x55e0 ≤ addr) → dChunkPlain.find? (fun w => w.byteAddr == addr) = none := hChunkPlainP.2.2.1
  have hCP_off : ∀ s, s < 16 → dChunkPlain.find? (fun w => w.byteAddr == regChunkOffset s) =
      if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) }
      else none := hChunkPlainP.2.2.2.1
  have hCP_sz : ∀ s, s < 16 → dChunkPlain.find? (fun w => w.byteAddr == regChunkSize s) =
      if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }
      else none := hChunkPlainP.2.2.2.2
  have hCB_range : ∀ w ∈ dChunkBars.toList, 0x5520 ≤ w.byteAddr ∧ w.byteAddr < 0x5560 := hChunkBarsP.1
  have hCB_nodup : (dChunkBars.toList.map (·.byteAddr)).Nodup := hChunkBarsP.2.1
  have hCB_out : ∀ addr, (addr < 0x5520 ∨ 0x5560 ≤ addr) → dChunkBars.find? (fun w => w.byteAddr == addr) = none := hChunkBarsP.2.2.1
  have hCB_sl : ∀ s, s < 16 → dChunkBars.find? (fun w => w.byteAddr == regChunkSlot s) =
      if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt,
                           barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }
      else none := hChunkBarsP.2.2.2
  -- Generic helper to discharge the 16-slot verification loop symbolically
  have hVerifyChunkLoop : ∀ (ws : Array DecodedWrite),
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkSlot s) =
        if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) } else none) →
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkOffset s) =
        if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) } else none) →
      (∀ s, s < 16 → ws.find? (fun w => w.byteAddr == regChunkSize s) =
        if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) } else none) →
      forIn (m := Except String) (List.range' 0 16) () (fun s _ => do
        let slotW? := ws.find? (fun w => w.byteAddr == regChunkSlot s)
        let offW? := ws.find? (fun w => w.byteAddr == regChunkOffset s)
        let sizeW? := ws.find? (fun w => w.byteAddr == regChunkSize s)
        if s < m then
          let some sw := slotW? | throw s!"task 0: neMatmul missing required active chunk slot {s} ({toHex (regChunkSlot s)})"
          let some ow := offW? | throw s!"task 0: neMatmul missing chunkOffset[{s}] ({toHex (regChunkOffset s)})"
          let some szw := sizeW? | throw s!"task 0: neMatmul missing chunkSize[{s}] ({toHex (regChunkSize s)})"
          let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
          let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
          let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
          let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
          let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
          if en != 1 then throw s!"task 0: neMatmul active chunk slot {s} must set enable=1"
          if slotTask.toNat != 0 then throw s!"task 0: neMatmul chunk slot {s} task={slotTask} != header taskId=0"
          if on20 != 1 || prodBit != 0 || keepLiveBit != 0 then
            throw s!"task 0: external-input neMatmul chunk slot {s} must encode 0x21 (got {toHex sw.value.toNat})"
          if sw.barSlot != some barSlotConfigZero then
            throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must use BAR slot {barSlotConfigZero} config relocation"
          if sw.recordLen != 1 then
            throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must be a single-word BAR slot {barSlotConfigZero} record (got {sw.recordLen} words)"
          let expOff := s * chunkSize
          if ow.value.toNat != expOff then throw s!"task 0: neMatmul chunkOffset[{s}]={ow.value} != expected {expOff}"
          if szw.value.toNat != chunkSize then throw s!"task 0: neMatmul chunkSize[{s}]={szw.value} != expected {chunkSize}"
          pure (.yield ())
        else
          if offW?.isSome || sizeW?.isSome then throw s!"task 0: neMatmul inactive chunk slot {s} must omit offset/size registers"
          match slotW? with
          | none => pure (.yield ())
          | some _ => throw "") = .ok () := by
    intro ws hSl hOff hSz
    have hGen : ∀ (len start : Nat), start + len ≤ 16 →
        forIn (m := Except String) (List.range' start len) () (fun s _ => do
          let slotW? := ws.find? (fun w => w.byteAddr == regChunkSlot s)
          let offW? := ws.find? (fun w => w.byteAddr == regChunkOffset s)
          let sizeW? := ws.find? (fun w => w.byteAddr == regChunkSize s)
          if s < m then
            let some sw := slotW? | throw s!"task 0: neMatmul missing required active chunk slot {s} ({toHex (regChunkSlot s)})"
            let some ow := offW? | throw s!"task 0: neMatmul missing chunkOffset[{s}] ({toHex (regChunkOffset s)})"
            let some szw := sizeW? | throw s!"task 0: neMatmul missing chunkSize[{s}] ({toHex (regChunkSize s)})"
            let en ← decodeFieldChecked chunkSlotDynLayout sw.value "enable"
            let on20 ← decodeFieldChecked chunkSlotDynLayout sw.value "on20"
            let prodBit ← decodeFieldChecked chunkSlotDynLayout sw.value "produced"
            let keepLiveBit ← decodeFieldChecked chunkSlotDynLayout sw.value "keepLive"
            let slotTask ← decodeFieldChecked chunkSlotDynLayout sw.value "task"
            if en != 1 then throw s!"task 0: neMatmul active chunk slot {s} must set enable=1"
            if slotTask.toNat != 0 then throw s!"task 0: neMatmul chunk slot {s} task={slotTask} != header taskId=0"
            if on20 != 1 || prodBit != 0 || keepLiveBit != 0 then
              throw s!"task 0: external-input neMatmul chunk slot {s} must encode 0x21 (got {toHex sw.value.toNat})"
            if sw.barSlot != some barSlotConfigZero then
              throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must use BAR slot {barSlotConfigZero} config relocation"
            if sw.recordLen != 1 then
              throw s!"task 0: external-input neMatmul chunk slot {s} ({toHex (regChunkSlot s)}) must be a single-word BAR slot {barSlotConfigZero} record (got {sw.recordLen} words)"
            let expOff := s * chunkSize
            if ow.value.toNat != expOff then throw s!"task 0: neMatmul chunkOffset[{s}]={ow.value} != expected {expOff}"
            if szw.value.toNat != chunkSize then throw s!"task 0: neMatmul chunkSize[{s}]={szw.value} != expected {chunkSize}"
            pure (.yield ())
          else
            if offW?.isSome || sizeW?.isSome then throw s!"task 0: neMatmul inactive chunk slot {s} must omit offset/size registers"
            match slotW? with
            | none => pure (.yield ())
            | some _ => throw "") = .ok () := by
      intro len
      induction len with
      | zero => intro _ _; rfl
      | succ l ih =>
        intro start hB
        simp only [List.range', List.forIn_cons, hSl start (by omega), hOff start (by omega), hSz start (by omega)]
        by_cases hsm : start < m
        · have hOffN : (start * chunkSize).toUInt32.toNat = start * chunkSize :=
            c5_u32_toNat_eq _ (hChunkMulU32 start (by omega))
          simp only [hsm, ↓reduceIte, hSEEn, hSE20, hSEProd, hSEKeep, hSETask, hOffN, hChunkN,
            bind, Except.bind, pure, Except.pure, bne_self_eq_false, Bool.or_false, Bool.false_eq_true]
          exact ih (start + 1) (by omega)
        · simp only [hsm, ↓reduceIte, Option.isSome_none, Bool.or_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
          exact ih (start + 1) (by omega)
    exact hGen 16 0 (by omega)
  have hL2F : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + m * chs ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + m * chs ≤ srcStageBase) := by
    have h := hL2Fit'; dsimp only [szRes] at h; rw [hDirEq] at h; simpa using h
  have hResFitF : resStageBase + m * chs ≤ l2CapacityBytes := hL2F.2.1
  have hResRowU32 : m * chs ≤ maxU32Nat := by
    have h1 : m * chs ≤ resStageBase + m * chs := Nat.le_add_left _ _
    have h2 : l2CapacityBytes ≤ maxU32Nat := by decide
    exact Nat.le_trans h1 (Nat.le_trans hResFitF h2)
  have hResRN : (m * chs).toUInt32.toNat = m * chs := c5_u32_toNat_eq _ hResRowU32
  have hResCap : ¬ (resStageBase + m * chs > l2CapacityBytes) := Nat.not_lt.mpr hResFitF
  have hOlapF : (srcStageBase < resStageBase + m * chs ∧ resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩
    rcases hL2F.2.2 with h1 | h2
    · exact Nat.not_le_of_lt hb h1
    · exact Nat.not_le_of_lt ha h2
  have hDirLt : ¬ (min 32 nCols ≤ target.profile.directThreshold 0 shMax) := of_decide_eq_false hDirEq
  have hDynVal : (if m > 1 then m else 1) * chunkSize = m * chunkSize := by
    by_cases hm1 : m > 1
    · simp [hm1]
    · have hmEq1 : m = 1 := by omega
      simp [hmEq1]
  have hDyn : isDyn = true := hDyn0
  let pPre : Array RegWrite :=
    #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
      { byteAddr := regCin, value := k.toUInt32 },
      { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
      { byteAddr := regCout, value := m.toUInt32 },
      { byteAddr := regConvCfg, value := wConvCfg }, { byteAddr := regTH, value := wTH },
      { byteAddr := regNeCommon, value := wNeCom }, { byteAddr := regNeTile, value := wNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
      { byteAddr := regNeCfg, value := neCfgDynValue target }, { byteAddr := regNeOp, value := neOpMatmul },
      { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS }] ++
    (if isDyn then #[{ byteAddr := regKernelRoundStride, value := (m * chunkSize).toUInt32 }] else #[]) ++
    #[{ byteAddr := regSrc2Cfg, value := src2CfgValue }]
  let pPost : Array RegWrite :=
    #[{ byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
      { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
      { byteAddr := regSrc1RowStride, value := sz1.toUInt32 },
      { byteAddr := regSrc1RowBytesA, value := sz1.toUInt32 },
      { byteAddr := regSrc1RowBytesB, value := sz1.toUInt32 },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
      { byteAddr := regSrc1DmaPlaneStride, value := rowBN.toUInt32 },
      { byteAddr := regResBase, value := resStageBase.toUInt32 },
      { byteAddr := regResFmt, value := resFmtWordP1 },
      { byteAddr := regResChanStride, value := chs.toUInt32 },
      { byteAddr := regResRowStride, value := (m * chs).toUInt32 },
      { byteAddr := regResRowBytesA, value := (m * chs).toUInt32 },
      { byteAddr := regResRowBytesB, value := (m * chs).toUInt32 }] ++
    (if isDyn then #[{ byteAddr := regResDmaPlaneStride, value := rowBN.toUInt32 }] else #[]) ++
    #[{ byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]
  let bPre : Array BarRegWrite :=
    #[{ baseByteAddr := regKernelBaseLo, barSlot := aSlot, values := #[(m0 * chunkSize).toUInt32, 0] }]
  let bPost : Array BarRegWrite :=
    #[{ baseByteAddr := regSrc1BaseLo, barSlot := bSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := ySlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }]
  let tdOut : TaskDesc := {
    taskId := 0, logNE := f, eneOverride := some (f + 1), isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites := pPre ++ chunkPlain ++ pPost,
    barWrites := bPre ++ chunkBars ++ bPost,
    kernelRelocs := #[]
  }
  have hTdE : emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok tdOut := by
    have hRes := emitNeMatmulTask_ext_eval target m k nCols m0 totalM shPref shMax srcStageBase resStageBase
      scaleBits direct isDyn aSlot bSlot ySlot
      wWin wHin wConvCfg wTH wNeCom wNeTile wNeScale wKS wSrc1Cfg wResCfg wSlotExt wSlotProd wSlotOff wSrc1Dep wResDep wOut2
      hM hTotalM hK hChunk64K hN hScale rfl hKernOffU32 hSrcU32 hResU32 hChsU32 hSz1U32 (fun _ => hResRowU32) hRowBNU32 hChunkMulU32 hKernAnd hKernHi
      hWinE (by simpa using hHinE) hConvE (by simpa using hTHE) hNeComE
      (by simpa [encodeNeConvTileWord, natToU32Checked, maxU32Nat, bind, Except.bind] using hNeTileE)
      hNeCfgE hNeScaleE hKSE hSrc1CfgRaw hResCfgRaw hSlotExtE hSlotProdE hSlotOffE hSrc1DepRaw hResDepE hOut2E
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, f, stripW, chs, sz1, chunkSize, rowBN, pPre, pPost, bPre, bPost, chunkPlain, chunkBars,
      hDirEq, Bool.not_false, ↓reduceIte, List.append_toArray, List.cons_append, List.nil_append]
  suffices hVer : ∃ l2 dr sy, verifyNeMatmulTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neMatmul, engine := .ne, isNeCompute := true,
            isMultiBatch := false, liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let dPPre : Array DecodedWrite := pPre.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })
  let dPPost : Array DecodedWrite := pPost.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })
  let dBPre : Array DecodedWrite := bPre.flatMap (fun b => (Array.range b.values.size).map (fun i => { byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot, recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) }))
  let dBPost : Array DecodedWrite := bPost.flatMap (fun b => (Array.range b.values.size).map (fun i => { byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot, recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) }))
  have hWsEq : decodedWritesOfTaskDesc tdOut payloadOff = (dPPre ++ dChunkPlain ++ dPPost) ++ (dBPre ++ dChunkBars ++ dBPost) := by
    unfold decodedWritesOfTaskDesc
    dsimp only [tdOut, dPPre, dChunkPlain, dPPost, dBPre, dChunkBars, dBPost]
    rw [c5_barWrites_foldl_eq_flatMap]
    simp only [Array.map_append, Array.flatMap_append]
  have hFixNd : ((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)).Nodup := by
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    simp only [dPPre, dPPost, dBPre, dBPost, pPre, pPost, bPre, bPost, hDyn, ↓reduceIte,
      Array.toList_append, Array.toList_map, Array.toList_flatMap, List.map_append,
      List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil,
      hR1, hR2, List.map_cons, List.map_nil, List.append_nil]
    decide
  have hFixOut : ∀ w ∈ (dPPre ++ dPPost ++ dBPre ++ dBPost).toList, w.byteAddr < 0x5520 ∨ 0x55e0 ≤ w.byteAddr := by
    intro w hw
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    have hAll : ((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)).all (fun a => decide (a < 0x5520 ∨ 0x55e0 ≤ a)) = true := by
      simp only [dPPre, dPPost, dBPre, dBPost, pPre, pPost, bPre, bPost, hDyn, ↓reduceIte,
        Array.toList_append, Array.toList_map, Array.toList_flatMap, List.map_append,
        List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil,
        hR1, hR2, List.map_cons, List.map_nil, List.append_nil]
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hw))
  have hNoDupAll : ((decodedWritesOfTaskDesc tdOut payloadOff).toList.map (·.byteAddr)).Nodup := by
    rw [hWsEq]
    have hPerm : (((dPPre ++ dChunkPlain ++ dPPost) ++ (dBPre ++ dChunkBars ++ dBPost)).toList.map (·.byteAddr)).Perm
        (((dPPre ++ dPPost ++ dBPre ++ dBPost).toList.map (·.byteAddr)) ++
         (dChunkPlain.toList.map (·.byteAddr)) ++ (dChunkBars.toList.map (·.byteAddr))) := by
      simp only [Array.toList_append, List.map_append, List.append_assoc]
      let l1 := dPPre.toList.map (·.byteAddr)
      let l2 := dChunkPlain.toList.map (·.byteAddr)
      let l3 := dPPost.toList.map (·.byteAddr)
      let l4 := dBPre.toList.map (·.byteAddr)
      let l5 := dChunkBars.toList.map (·.byteAddr)
      let l6 := dBPost.toList.map (·.byteAddr)
      change List.Perm (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6))))) (l1 ++ (l3 ++ (l4 ++ (l6 ++ (l2 ++ l5)))))
      apply List.Perm.append_left l1
      have h1 : List.Perm (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6)))) (l3 ++ (l4 ++ (l5 ++ l6)) ++ l2) := List.perm_append_comm
      have h2 : List.Perm (l3 ++ (l4 ++ (l5 ++ l6)) ++ l2) (l3 ++ (l4 ++ (l6 ++ l5)) ++ l2) := by
        apply List.Perm.append_right l2
        exact List.Perm.append_left l3 (List.Perm.append_left l4 List.perm_append_comm)
      have h3 : List.Perm (l3 ++ (l4 ++ (l6 ++ l5)) ++ l2) (l3 ++ (l4 ++ (l6 ++ (l2 ++ l5)))) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left l3 (List.Perm.append_left l4 (List.Perm.append_left l6 List.perm_append_comm))
      exact h1.trans (h2.trans h3)
    rw [hPerm.nodup_iff]
    apply c5_nodup_append_of_disj
    · apply c5_nodup_append_of_disj hFixNd hCP_nodup
      intro a ha hc
      rcases List.mem_map.mp ha with ⟨w1, hw1, rfl⟩
      rcases List.mem_map.mp hc with ⟨w2, hw2, heq⟩
      have := hFixOut w1 hw1; have := hCP_range w2 hw2; omega
    · exact hCB_nodup
    · intro a ha hb
      rcases List.mem_map.mp hb with ⟨w2, hw2, rfl⟩
      have h2 := hCB_range w2 hw2
      simp only [List.mem_append] at ha
      rcases ha with hf | hc
      · rcases List.mem_map.mp hf with ⟨w1, hw1, heq⟩; have := hFixOut w1 hw1; omega
      · rcases List.mem_map.mp hc with ⟨w1, hw1, heq⟩; have := hCP_range w1 hw1; omega
  have hNoUnmodAll : ((decodedWritesOfTaskDesc tdOut payloadOff).toList.map (·.byteAddr)).all
      (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
    rw [List.all_eq_true]
    intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    rw [hWsEq] at hw
    simp only [Array.toList_append, List.mem_append] at hw
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · have hAll : (dPPre.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        simp [dPPre, pPre, hDyn, regSrc1DmaCrop, regResDmaViewOff, regResDmaWarWait,
          regWin, regHin, regCin, regWout, regHout, regCout, regConvCfg, regTH, regNeCommon, regNeTile,
          regTargetCfg, regSrc1Cfg, regResCfg, regNeCfg, regNeOp, regNeScale, regKernelStage,
          regKernelRoundStride, regSrc2Cfg]
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hp)
    · have := hCP_range w hc; unfold regSrc1DmaCrop regResDmaViewOff regResDmaWarWait; simp; omega
    · have hAll : (dPPost.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        simp [dPPost, pPost, hDyn, regSrc1DmaCrop, regResDmaViewOff, regResDmaWarWait,
          regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB,
          regSrc1DmaCfg, regSrc1Fmt, regSrc1DmaPlaneStride, regResBase, regResFmt,
          regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
          regResDmaPlaneStride, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hpo)
    · have hAll : (dBPre.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        have hFlat : dBPre.toList.map (·.byteAddr) = [regKernelBaseLo, regKernelBaseHi] := by
          dsimp only [dBPre, bPre]
          simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
            List.size_toArray, List.length_cons, List.length_nil, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
        rw [hFlat]; decide
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hb)
    · have := hCB_range w hcb; unfold regSrc1DmaCrop regResDmaViewOff regResDmaWarWait; simp; omega
    · have hAll : (dBPost.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true := by
        have hFlat : dBPost.toList.map (·.byteAddr) = [regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep] := by
          dsimp only [dBPost, bPost]
          simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
            List.size_toArray, List.length_cons, List.length_nil, hR1, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
        rw [hFlat]; decide
      exact List.all_eq_true.mp hAll w.byteAddr (List.mem_map_of_mem hbo)
  have hFindFix : ∀ addr, (addr < 0x5520 ∨ 0x55e0 ≤ addr) →
      (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == addr) =
      ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == addr) := by
    intro addr ha
    rw [hWsEq]
    simp only [Array.find?_append, hCP_out addr (by omega), hCB_out addr (by omega), Option.or_none]
  have hFixNoneInChunk : ∀ addr, (0x5520 ≤ addr ∧ addr < 0x55e0) →
      dPPre.find? (fun w => w.byteAddr == addr) = none ∧
      dPPost.find? (fun w => w.byteAddr == addr) = none ∧
      dBPre.find? (fun w => w.byteAddr == addr) = none ∧
      dBPost.find? (fun w => w.byteAddr == addr) = none := by
    intro addr ha
    have hNoneOf : ∀ (arr : Array DecodedWrite), (∀ w ∈ arr.toList, w.byteAddr < 0x5520 ∨ 0x55e0 ≤ w.byteAddr) →
        arr.find? (fun w => w.byteAddr == addr) = none := by
      intro arr hR
      rw [← Array.find?_toList]
      cases hf : arr.toList.find? (fun w => w.byteAddr == addr) with
      | none => rfl
      | some w =>
        have hmem := List.mem_of_find?_eq_some hf
        have heq : w.byteAddr = addr := by simpa using List.find?_some hf
        have := hR w hmem; omega
    exact ⟨hNoneOf dPPre (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dPPost (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dBPre (fun w hw => hFixOut w (by simp [hw])),
           hNoneOf dBPost (fun w hw => hFixOut w (by simp [hw]))⟩
  have hFindSl : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkSlot s) =
      if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) } else none := by
    intro s hs
    have hBnd : 0x5520 ≤ regChunkSlot s ∧ regChunkSlot s < 0x5560 := by unfold regChunkSlot; omega
    have hF := hFixNoneInChunk (regChunkSlot s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCP_out (regChunkSlot s) (Or.inl hBnd.2), hCB_sl s hs, Option.none_or, Option.or_none]
  have hFindOff : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkOffset s) =
      if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) } else none := by
    intro s hs
    have hBnd : 0x5560 ≤ regChunkOffset s ∧ regChunkOffset s < 0x55a0 := by unfold regChunkOffset; omega
    have hF := hFixNoneInChunk (regChunkOffset s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCB_out (regChunkOffset s) (Or.inr hBnd.1), hCP_off s hs, Option.none_or, Option.or_none]
  have hFindSz : ∀ s, s < 16 → (decodedWritesOfTaskDesc tdOut payloadOff).find? (fun w => w.byteAddr == regChunkSize s) =
      if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) } else none := by
    intro s hs
    have hBnd : 0x55a0 ≤ regChunkSize s ∧ regChunkSize s < 0x55e0 := by unfold regChunkSize; omega
    have hF := hFixNoneInChunk (regChunkSize s) (by omega)
    rw [hWsEq]; simp only [Array.find?_append, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hCB_out (regChunkSize s) (Or.inr (by omega)), hCP_sz s hs, Option.none_or, Option.or_none]
  have hChunkV := hVerifyChunkLoop (decodedWritesOfTaskDesc tdOut payloadOff) hFindSl hFindOff hFindSz
  let wsO : Array DecodedWrite := decodedWritesOfTaskDesc tdOut payloadOff
  have hWsO : wsO = decodedWritesOfTaskDesc tdOut payloadOff := rfl
  clear_value wsO
  let tMm : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tMm := by
    unfold decodedTaskOfTaskDesc; rw [hHdrEq, ← hWsO]; rfl
  have hFixLookup : ∀ addr (hOut : addr < 0x5520 ∨ 0x55e0 ≤ addr),
      tMm.writes.find? (fun w => w.byteAddr == addr) = ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == addr) :=
    fun addr hOut => by dsimp only [tMm]; rw [hWsO]; exact hFindFix addr hOut
  have hFixFlat : (dPPre ++ dPPost) ++ (dBPre ++ dBPost) =
      (pPre.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr }) ++
       pPost.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })) ++
      #[{ byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
        { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
        { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
        { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
        { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
        { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
        { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
        { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
    have hR1 : Array.range 1 = #[0] := rfl
    have hR2 : Array.range 2 = #[0, 1] := rfl
    have h1 : dBPre.toList = [
        { byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
        { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi }] := by
      dsimp only [dBPre, bPre]
      simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
        List.size_toArray, List.length_cons, List.length_nil, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
    have h2 : dBPost.toList = [
        { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
        { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
        { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
        { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
        { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
        { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
      dsimp only [dBPost, bPost]
      simp only [Array.toList_flatMap, Array.toList_map, List.flatMap_cons, List.flatMap_nil,
        List.size_toArray, List.length_cons, List.length_nil, hR1, hR2, List.map_cons, List.map_nil, List.append_nil]; rfl
    exact congrArg ((dPPre ++ dPPost) ++ ·) (Array.toList_inj.mp (by rw [Array.toList_append, h1, h2]; rfl))
  have hFixList : ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).toList =
      (pPre.toList.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr }) ++
       pPost.toList.map (fun w => { byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr })) ++
      [{ byteAddr := regKernelBaseLo, value := (m0 * chunkSize).toUInt32, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
       { byteAddr := regKernelBaseHi, value := 0, barSlot := some aSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
       { byteAddr := regSrc1BaseLo, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
       { byteAddr := regSrc1BaseHi, value := 0, barSlot := some bSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
       { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
       { byteAddr := regResBaseLo, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
       { byteAddr := regResBaseHi, value := 0, barSlot := some ySlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
       { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }] := by
    rw [hFixFlat]; simp only [Array.toList_append, Array.toList_map]
  have hReq : ∀ (addr : Nat) (lbl : String) (w : DecodedWrite), (addr < 0x5520 ∨ 0x55e0 ≤ addr) →
      ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).toList.find? (fun x => x.byteAddr == addr) = some w →
      (match tMm.writes.find? (fun x => x.byteAddr == addr) with | some x => pure x | none => throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite) = .ok w := by
    intro addr lbl w hOut hf; rw [hFixLookup addr hOut, ← Array.find?_toList, hf]; rfl
  have hMgt : (m > 1) ↔ isDyn = true := by simp [isDyn]
  have hM1Check : (m * 1 > 1) ↔ isDyn = true := by simp [isDyn]
  have hRoundN : (m * chunkSize).toUInt32.toNat = m * chunkSize := c5_u32_toNat_eq _ (hChunkMulU32 m (by omega))
  rw [hTaskEq]; unfold verifyNeMatmulTaskMulti; rw [hTgt, hNoReloc]
  -- 1. Header (`size == 9`)
  refine c5_bind_ok (by
    change (if (9 == 9) then _ >>= fun (r : Nat × Nat × UInt32) => pure (r.1, r.2.1, r.2.2, (none : Option Nat)) else _) = (Except.ok (0, f + 1, 0, none) : Except String _)
    refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tMm false false _ h0 h2 (taskHeaderWord4Multi target true true) h8
      totalWords (f + 1) rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
      (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) hF1N
      ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
    rfl) ?_
  -- 2. NoDup, NoUnmod, NoReloc
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok tMm.writes s!"task {tMm.taskIndex}" (by dsimp only [tMm]; rw [hWsO]; exact hNoDupAll)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok tMm.writes s!"task {tMm.taskIndex}" (by dsimp only [tMm]; rw [hWsO]; exact hNoUnmodAll)) ?_
  have hNoRelocLoop :
      forIn (m := Except String) tMm.writes () (fun w _ => do
        if (#[] : Array UInt32).contains w.payloadOffset.toUInt32 then
          throw s!"{s!"task {tMm.taskIndex}"}: neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation"
        pure (.yield ())) = .ok () := by
    rw [← Array.forIn_toList]
    generalize tMm.writes.toList = xs
    induction xs with
    | nil => rfl
    | cons w tl ih =>
      have hf : (#[] : Array UInt32).contains w.payloadOffset.toUInt32 = false := by simp
      simp only [List.forIn_cons, hf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact ih
  refine c5_bind_ok hNoRelocLoop ?_
  -- 3. Common regs
  refine c5_bind_ok (hReq regWin _ _ (by unfold regWin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regHin _ _ (by unfold regHin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regCin _ _ (by unfold regCin; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regWout _ _ (by unfold regWout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regHout _ _ (by unfold regHout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regCout _ _ (by unfold regCout; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regConvCfg _ _ (by unfold regConvCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regTH _ _ (by unfold regTH; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regNeCommon _ _ (by unfold regNeCommon; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regNeTile _ _ (by unfold regNeTile; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regTargetCfg _ _ (by unfold regTargetCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hWinD (c5_bind_ok hHinD (c5_bind_ok (c5_dim16_rename hWinD) (c5_bind_ok (c5_dim16_rename hHinD) (c5_bind_ok hTHD ?_))))
  refine c5_match_dim_none_ok tMm.writes regBatchN "BatchN" (by
    rw [Array.find?_toList, hFixLookup regBatchN (by unfold regBatchN; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hWinN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCinN, hCoutN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCoutN]; omega) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hKwD (c5_bind_ok hKhD (c5_bind_ok hSxD (c5_bind_ok hSyD
    (c5_bind_ok hPlD (c5_bind_ok hPtD (c5_bind_ok hHxD (c5_bind_ok hVyD ?_)))))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hNCLo2 (c5_bind_ok hNCShP (c5_bind_ok hNCShM (c5_bind_ok hNCShX (c5_bind_ok hNCF (c5_bind_ok hNCDyn ?_)))))
  refine c5_if_neg_ok (by simp [hWinN]; split <;> rfl) ?_
  refine c5_if_neg_ok (by simp [hCoutN, isDyn]; split <;> rfl) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg (c5_bind_ok hNTFat (c5_bind_ok hNTWu ?_))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hFN]; omega) ?_
  refine c5_if_neg_ok (by simp [hFN, hCoutN]; exact hFSpec.2) ?_
  refine c5_if_neg_ok (by
    change ¬ (((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat < 8 || (128 : Nat) <<< 0 >>> shPref.toUInt32.toNat > 256) = true)
    simp only [hShPN]; dsimp only [stripW] at hStripB; simp; omega) ?_
  refine c5_if_neg_ok (by
    change ¬ (shMax.toUInt32.toNat < coverMin nCols.toUInt32.toNat ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 0)
    simp only [hWinN, hShPN, hShXN]; exact Nat.not_lt.mpr hCover) ?_
  -- 4. neCfg, neOp, neScale
  refine c5_bind_ok (hReq regNeCfg _ _ (by unfold regNeCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hNeCfgD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (hReq regNeOp _ _ (by unfold regNeOp; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (hReq regNeScale _ _ (by unfold regNeScale; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hNeScaleD ?_
  refine c5_if_neg_ok (by simp [hScaleNotInf]) ?_
  -- 5. kernelStage
  refine c5_bind_ok (hReq regKernelStage _ _ (by unfold regKernelStage; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok hKSD.1 (c5_bind_ok hKSD.2.1 (c5_bind_ok hKSD.2.2.1 (c5_bind_ok hKSD.2.2.2.1 (c5_bind_ok hKSD.2.2.2.2.1 (c5_bind_ok hKSD.2.2.2.2.2 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [tMm]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hCoutN, isDyn]) ?_
  -- 6. kernelBase
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regKernelBaseLo regKernelBaseHi _ _ _ _ _ aSlot (.surface surfA)
    (by rw [hFixLookup regKernelBaseLo (by unfold regKernelBaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regKernelBaseHi (by unfold regKernelBaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarA) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : Nat) <<< 32 ||| (m0 * chunkSize).toUInt32.toNat) % 64 != 0) = true; simp [hKernOff64]) ?_
  refine c5_if_neg_ok (by rw [hADir]; decide) ?_
  -- 7. chunkSize, kernelBatchStride, kernelRoundStride, bar0, chunkLoop, kEnd
  refine c5_if_neg_ok (by
    change ¬ ((alignUp (2 * k.toUInt32.toNat) 64 == 0 || decide (alignUp (2 * k.toUInt32.toNat) 64 > 65536)) = true)
    simp only [hCinN, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    dsimp only [chunkSize, matmulChunkSize, dmaLineBytes] at hChunkPos hChunk64K
    unfold maxKernelChunkBytes at hChunk64K; omega) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok _ _ _ _ (by
    rw [List.all_eq_true]; intro a ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (by
      intro hm
      have ⟨w, hw, hwa⟩ : ∃ w ∈ tMm.writes.toList, w.byteAddr = regKernelBatchStride := by simpa using hm
      have hf := hFixLookup regKernelBatchStride (by unfold regKernelBatchStride; omega)
      have hR : ((dPPre ++ dPPost) ++ (dBPre ++ dBPost)).find? (fun w => w.byteAddr == regKernelBatchStride) = none := by
        rw [← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
      rw [hR] at hf
      have hNone : tMm.writes.find? (fun w => w.byteAddr == regKernelBatchStride) = none := hf
      rw [← Array.find?_toList] at hNone
      have := List.find?_eq_none.mp hNone w hw; simp [hwa] at this))) ?_
  refine c5_bind_ok rfl ?_
  refine c5_if_pos_ok (by rw [hCoutN]; exact hDyn0) ?_
  refine c5_bind_ok (hReq regKernelRoundStride _ _ (by unfold regKernelRoundStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ ((m * chunkSize).toUInt32.toNat != (if m.toUInt32.toNat > 1 then m.toUInt32.toNat else 1) * alignUp (2 * k.toUInt32.toNat) 64) = true
    have hM1 : m > 1 := by simpa using hDyn0
    rw [hCoutN, hCinN, hRoundN]
    simp only [hM1, ↓reduceIte, chunkSize, matmulChunkSize, dmaLineBytes, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply c5_forIn_range'_unit_ok
    intro s _ hs
    dsimp +zetaHave only [tMm]
    have hSlS := hFindSl s hs; have hOffS := hFindOff s hs; have hSzS := hFindSz s hs
    rw [← hWsO] at hSlS hOffS hSzS
    by_cases hsm : s < m
    · simp only [hsm, ↓reduceIte] at hSlS hOffS hSzS
      have hOffN : (s * chunkSize).toUInt32.toNat = s * chunkSize :=
        c5_u32_toNat_eq _ (hChunkMulU32 s (by omega))
      refine c5_if_pos_ok (by rw [hCoutN]; exact hsm) ?_
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hSlS)
      rename_i sw hSl; have hSwEq := Option.some.inj (hSl.symm.trans hSlS); subst hSwEq
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hOffS)
      rename_i ow hOff; have hOwEq := Option.some.inj (hOff.symm.trans hOffS); subst hOwEq
      split; rotate_left; · rename_i _ h; exact False.elim (h _ hSzS)
      rename_i szw hSz; have hSzwEq := Option.some.inj (hSz.symm.trans hSzS); subst hSzwEq
      refine c5_bind_ok hSEEn (c5_bind_ok hSE20 (c5_bind_ok hSEProd (c5_bind_ok hSEKeep (c5_bind_ok hSETask ?_))))
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_pos_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by
        change ¬ ((s * chunkSize).toUInt32.toNat != s * alignUp (2 * k.toUInt32.toNat) 64) = true
        rw [hOffN, hCinN]; simp [chunkSize, matmulChunkSize, dmaLineBytes]) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat != alignUp (2 * k.toUInt32.toNat) 64) = true
        rw [hChunkN, hCinN]; simp [chunkSize, matmulChunkSize, dmaLineBytes]) ?_
      rfl
    · simp only [hsm, ↓reduceIte] at hSlS hOffS hSzS
      refine c5_if_neg_ok (by rw [hCoutN]; exact hsm) ?_
      have hOffN : (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = false := by rw [hOffS]; rfl
      have hSzN : (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome = false := by rw [hSzS]; rfl
      refine c5_if_neg_ok (by
        change ¬ ((wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome ||
                  (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome) = true
        simp [hOffN, hSzN]) ?_
      split
      · refine c5_if_neg_ok (by decide) ?_; rfl
      · rename_i sw hSome; exact absurd (hSome.symm.trans hSlS) (by simp)) ?_
  refine c5_if_neg_ok (by
    change ¬ (m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64 == 0 ||
      decide ((((0 : UInt32).toNat <<< 32 ||| (m0 * chunkSize).toUInt32.toNat) +
        (if 1 > 1 then (1 - 1) * (m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64) else 0)) +
        m.toUInt32.toNat * alignUp (2 * k.toUInt32.toNat) 64 > min surfA.span.toNat surfA.sect.size.toNat)) = true
    rw [hKernBN, hCoutN, hCinN]
    simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
      show ¬ (1 > 1) by omega, ↓reduceIte, Nat.add_zero, chunkSize, matmulChunkSize, dmaLineBytes]
    have hNZ : m * alignUp (2 * k) 64 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hChunkPos)
    have hCap' : ¬ (m0 * alignUp (2 * k) 64 + m * alignUp (2 * k) 64 > min surfA.span.toNat surfA.sect.size.toNat) := hACapNot
    simp [hNZ, hCap']) ?_
  -- 8. Port configs
  refine c5_bind_ok (hReq regSrc1Cfg _ _ (by unfold regSrc1Cfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (hReq regSrc2Cfg _ _ (by unfold regSrc2Cfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (hReq regResCfg _ _ (by unfold regResCfg; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg false _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  -- 9. Resolve DMA targets
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ bSlot (.surface surfB)
    (by rw [hFixLookup regSrc1BaseLo (by unfold regSrc1BaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regSrc1BaseHi (by unfold regSrc1BaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarB) ?_
  refine c5_if_neg_ok (by rw [hBDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hBH, hBW, hWinN]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info tMm.writes regResBaseLo regResBaseHi _ _ _ _ _ ySlot (.surface surfY)
    (by rw [hFixLookup regResBaseLo (by unfold regResBaseLo; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    (by rw [hFixLookup regResBaseHi (by unfold regResBaseHi; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl rfl hBarY) ?_
  refine c5_if_neg_ok (by rw [hYDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hYH, hYW, hWinN]) ?_
  refine c5_bind_ok rfl ?_
  -- 10. L2 staging (non-direct: resChanStride, resRowStride, resRowBytesA/B checked)
  refine c5_bind_ok (hReq regSrc1Base _ _ (by unfold regSrc1Base; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1ChanStride _ _ (by unfold regSrc1ChanStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowStride _ _ (by unfold regSrc1RowStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowBytesA _ _ (by unfold regSrc1RowBytesA; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regSrc1RowBytesB _ _ (by unfold regSrc1RowBytesB; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) = true
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ (sz1.toUInt32.toNat < k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      (sz1.toUInt32.toNat - k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true
    rw [hSz1N, hCinN, hWinN, hShPN]; simp [sz1, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ (sz1.toUInt32.toNat != k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      sz1.toUInt32.toNat != k.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) = true
    rw [hSz1N, hCinN, hWinN, hShPN]; simp [sz1, chs, stripW]) ?_
  refine c5_bind_ok (hReq regResBase _ _ (by unfold regResBase; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (false != decide (min 32 nCols.toUInt32.toNat ≤ target.profile.directThreshold 0 shMax.toUInt32.toNat)) = true
    rw [hWinN, hShXN]; simp [hDirLt]) ?_
  refine c5_bind_ok (hReq regResChanStride _ _ (by unfold regResChanStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowStride _ _ (by unfold regResRowStride; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowBytesA _ _ (by unfold regResRowBytesA; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_bind_ok (hReq regResRowBytesB _ _ (by unfold regResRowBytesB; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) = true
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((m * chs).toUInt32.toNat < m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      ((m * chs).toUInt32.toNat - m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((m * chs).toUInt32.toNat != m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32)) ||
      (m * chs).toUInt32.toNat != m.toUInt32.toNat * (2 * min (alignUp nCols.toUInt32.toNat 8) (max (128 >>> shPref.toUInt32.toNat) 32))) = true
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hSz1N]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hSz1N]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hResRN]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hM.1 hChsPos))
    (by simp only [hResBN, hResRN]; exact Nat.not_lt.mp hResCap) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hSz1N, hResRN]; exact Or.elim hL2F.2.2 (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega)))) ?_
  -- 11. DMA deps, formats, strides, bounds
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info tMm.writes regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tMm.taskIndex}"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0
    (by rw [hFixLookup regSrc1Dep (by unfold regSrc1Dep; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl hSDCode hSDTask hSDDist hSDK
    (by rw [hFixLookup regSrc1DmaCfg (by unfold regSrc1DmaCfg; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    rfl) ?_
  refine c5_bind_ok (hReq regSrc1Fmt _ _ (by unfold regSrc1Fmt; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) % 64 != 0) = true; decide) ?_
  have hS1RowNone : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = none := by
    rw [hFixLookup regSrc1DmaRowStride (by unfold regSrc1DmaRowStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  dsimp -zeta -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpS1Row
  split
  · rename_i wr hEq; exact absurd (hEq.symm.trans hS1RowNone) (by simp)
  dsimp -zeta -zetaHave only [jpS1Row]; clear jpS1Row
  have hS1PlaneSome : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) =
      some { byteAddr := regSrc1DmaPlaneStride, value := rowBN.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride } := by
    rw [hFixLookup regSrc1DmaPlaneStride (by unfold regSrc1DmaPlaneStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpS1Pl
  split
  case h_2 => rename_i hEq; exact absurd (hEq.symm.trans hS1PlaneSome) (by simp)
  rename_i wp hEq
  have hWpEq := Option.some.inj (hEq.symm.trans hS1PlaneSome); subst hWpEq
  refine c5_if_neg_ok (by
    change ¬ (rowBN.toUInt32.toNat < alignUp (2 * nCols.toUInt32.toNat) 64 || rowBN.toUInt32.toNat % 64 != 0) = true
    simp [hRowBNN, hWinN, hRowBN64, rowBN]) ?_
  dsimp -zeta -zetaHave only [jpS1Pl]; clear jpS1Pl
  refine c5_bind_ok rfl ?_
  have hS1NNone : tMm.writes.find? (fun w => w.byteAddr == regSrc1DmaNStride) = none := by
    rw [hFixLookup regSrc1DmaNStride (by unfold regSrc1DmaNStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpS1N
  split
  · rename_i wn hEq; exact absurd (hEq.symm.trans hS1NNone) (by simp)
  refine c5_if_neg_ok (by decide) ?_
  dsimp -zeta -zetaHave only [jpS1N]; clear jpS1N
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by
    change ¬ ((((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) +
      ((1 - 1) * (k.toUInt32.toNat * rowBN.toUInt32.toNat) +
        (k.toUInt32.toNat - 1) * rowBN.toUInt32.toNat + alignUp (2 * nCols.toUInt32.toNat) 64)) >
      min surfB.span.toNat surfB.sect.size.toNat)
    simp [hCinN, hWinN, hRowBNN, hBExtEq, rowBN, hBCapNot]) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (hReq regResDep _ _ (by unfold regResDep; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (hReq regResFmt _ _ (by unfold regResFmt; omega) (by rw [hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) % 64 != 0) = true; decide) ?_
  have hResRowNone : tMm.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = none := by
    rw [hFixLookup regResDmaRowStride (by unfold regResDmaRowStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  dsimp -zeta -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpResRow
  split
  · rename_i wr hEq; exact absurd (hEq.symm.trans hResRowNone) (by simp)
  dsimp -zeta -zetaHave only [jpResRow]; clear jpResRow
  have hResPlaneSome : tMm.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) =
      some { byteAddr := regResDmaPlaneStride, value := rowBN.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride } := by
    rw [hFixLookup regResDmaPlaneStride (by unfold regResDmaPlaneStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpResPl
  split
  case h_2 => rename_i hEq; exact absurd (hEq.symm.trans hResPlaneSome) (by simp)
  rename_i wp hEq
  have hWpEq := Option.some.inj (hEq.symm.trans hResPlaneSome); subst hWpEq
  refine c5_if_neg_ok (by
    change ¬ (rowBN.toUInt32.toNat < alignUp (2 * nCols.toUInt32.toNat) 64 || rowBN.toUInt32.toNat % 64 != 0) = true
    simp [hRowBNN, hWinN, hRowBN64, rowBN]) ?_
  dsimp -zeta -zetaHave only [jpResPl]; clear jpResPl
  refine c5_bind_ok rfl ?_
  have hResNNone : tMm.writes.find? (fun w => w.byteAddr == regResDmaNStride) = none := by
    rw [hFixLookup regResDmaNStride (by unfold regResDmaNStride; omega), ← Array.find?_toList, hFixList]
    simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl
  extract_lets -underBinder +onlyGivenNames jpResN
  split
  · rename_i wn hEq; exact absurd (hEq.symm.trans hResNNone) (by simp)
  refine c5_if_neg_ok (by decide) ?_
  dsimp -zeta -zetaHave only [jpResN]; clear jpResN
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by
    change ¬ ((((0 : UInt32).toNat <<< 32 ||| (0 : UInt32).toNat) +
      ((if 1 > 1 then (1 - 1) * (m.toUInt32.toNat * rowBN.toUInt32.toNat) else 0) +
        (m.toUInt32.toNat - 1) * rowBN.toUInt32.toNat + alignUp (2 * nCols.toUInt32.toNat) 64)) >
      min surfY.span.toNat surfY.sect.size.toNat)
    simp [hCoutN, hWinN, hRowBNN, hYExtEq, rowBN, hYCapNot]) ?_
  -- Intra-task scratch overlap loop (all 3 accesses are `.surface`, never `.scratch`!)
  refine c5_bind_ok (by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Array.size_push, Array.size_empty,
      show ([:0 + 1 + 1 + 1]).size = 3 from rfl, List.range', List.forIn_cons, List.forIn_nil,
      show ([1 : 0 + 1 + 1 + 1]).size = 2 from rfl, show ([2 : 0 + 1 + 1 + 1]).size = 1 from rfl,
      show ([3 : 0 + 1 + 1 + 1]).size = 0 from rfl,
      bind, Except.bind, pure, Except.pure]; rfl) ?_
  -- 12. Output stage, allowlist, barAllowed
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok tMm.writes s!"task {tMm.taskIndex}"
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 }
    (by rw [hFixLookup regOut0 (by unfold regOut0; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut1 (by unfold regOut1; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut2 (by unfold regOut2; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl)
    hOut2F hOut2T
    (by rw [hFixLookup regOut3 (by unfold regOut3; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut4 (by unfold regOut4; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl
    (by rw [hFixLookup regOut5 (by unfold regOut5; omega), ← Array.find?_toList, hFixList]; simp only [pPre, pPost, hDyn, ↓reduceIte, Array.toList_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rfl) rfl) ?_
  dsimp +zetaHave only [tMm]
  simp only [hCoutN, hM1Check, hDyn, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
    show ¬ (1 > 1) by omega, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  refine c5_bind_ok (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact c5_matmul_allowedLoop_except wsO m _) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok _ _ _ (by
    rw [List.all_eq_true]; intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    rw [hWsO, hWsEq] at hw; simp only [Array.toList_append, List.mem_append] at hw
    apply List.contains_iff_mem.mpr
    let baseAllowed : Array Nat :=
      (#[regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regConvCfg, regTH, regNeCommon, regNeTile,
         regTargetCfg, regSrc1Cfg, regSrc1Base, regResCfg, regResBase, regNeCfg, regNeOp, regNeScale,
         regKernelStage, regKernelBaseLo, regKernelBaseHi].push regKernelRoundStride).push regSrc2Cfg ++
       #[regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg,
         regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1DmaNStride, regSrc1Fmt] ++
       #[regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResDmaNStride, regResFmt] ++
       #[regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB] ++
       #[regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
    have hMem := c5_matmul_allowedLoop_mem wsO m hM.2 baseAllowed
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · apply hMem.1
      have hSub : (dPPre.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dPPre, pPre, baseAllowed, hDyn, ↓reduceIte, Array.toList_append, Array.toList_push, Array.toList_map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hp))
    · obtain ⟨_, s, hsm, hEq⟩ := c5_matmul_chunkPlain_mem m chunkSize payloadOff w hc
      rcases hEq with h1 | h2
      · rw [h1]; exact (hMem.2 s hsm).2.1
      · rw [h2]; exact (hMem.2 s hsm).2.2
    · apply hMem.1
      have hSub : (dPPost.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dPPost, pPost, baseAllowed, hDyn, ↓reduceIte, Array.toList_append, Array.toList_push, Array.toList_map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hpo))
    · apply hMem.1
      have hR2 : Array.range 2 = #[0, 1] := rfl
      have hSub : (dBPre.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dBPre, bPre, baseAllowed, Array.toList_flatMap, Array.toList_map, Array.toList_append, Array.toList_push,
          List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR2,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hb))
    · obtain ⟨s, hsm, hEq⟩ := c5_matmul_chunkBars_mem m wSlotExt payloadOff w hcb
      rw [hEq]; exact (hMem.2 s hsm).1
    · apply hMem.1
      have hR1 : Array.range 1 = #[0] := rfl
      have hR2 : Array.range 2 = #[0, 1] := rfl
      have hSub : (dBPost.toList.map (·.byteAddr)).all (fun x => baseAllowed.toList.contains x) = true := by
        simp only [dBPost, bPost, baseAllowed, Array.toList_flatMap, Array.toList_map, Array.toList_append, Array.toList_push,
          List.flatMap_cons, List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR1, hR2,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hbo)))) ?_
  refine c5_bind_ok (by
    have hSzM : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hSzM]
    exact c5_forIn_except_pure (List.range' 0 m) _ (fun s (r : Array Nat) => r.push (regChunkSlot s))) ?_
  refine c5_bind_ok (by
    have hBarM := c5_matmul_barAllowedLoop_mem m
      (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep])
    apply c5_forIn_array_unit_ok
    intro w hw
    rw [hWsO, hWsEq] at hw; simp only [Array.toList_append, List.mem_append] at hw
    rcases hw with ((hp | hc) | hpo) | ((hb | hcb) | hbo)
    · rw [Array.toList_map, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl
    · have hN := (c5_matmul_chunkPlain_mem m chunkSize payloadOff w hc).1; simp [hN, pure, Except.pure]
    · rw [Array.toList_map, List.mem_map] at hpo; rcases hpo with ⟨_, _, rfl⟩; rfl
    · have hIn : w.byteAddr ∈ (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList := by
        have hR2 : Array.range 2 = #[0, 1] := rfl
        have hSub : (dBPre.toList.map (·.byteAddr)).all (fun x => (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList.contains x) = true := by
          simp only [dBPre, bPre, Array.toList_flatMap, Array.toList_map, Array.toList_append, List.flatMap_cons,
            List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR2,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hb))
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hBarM.1 _ hIn))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · obtain ⟨s, hsm, hEq⟩ := c5_matmul_chunkBars_mem m wSlotExt payloadOff w hcb
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hEq ▸ hBarM.2 s hsm))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hIn : w.byteAddr ∈ (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList := by
        have hR1 : Array.range 1 = #[0] := rfl
        have hR2 : Array.range 2 = #[0, 1] := rfl
        have hSub : (dBPost.toList.map (·.byteAddr)).all (fun x => (#[regKernelBaseLo, regKernelBaseHi] ++ #[regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep] ++ #[regResBaseLo, regResBaseHi, regResDep]).toList.contains x) = true := by
          simp only [dBPost, bPost, Array.toList_flatMap, Array.toList_map, Array.toList_append, List.flatMap_cons,
            List.flatMap_nil, List.size_toArray, List.length_cons, List.length_nil, hR1, hR2,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]; decide
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub w.byteAddr (List.mem_map_of_mem hbo))
      have hC : _ := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (hBarM.1 _ hIn))
      cases w.barSlot with | none => rfl | some _ => simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
  rfl



/-- **Deliverable 3.5 (Real `emitNeMatmulTask` / `buildMatmulTaskMulti` → Real TCB `verifyNeMatmulTaskMulti`)**:
    For a single NE/PE task that is both first and last (`totalTasks = 1`, task id 0, default
    `TaskSyncInfo`), reading its input from a BAR-bound input surface and writing its result to a
    BAR-bound output surface (no L2-resident or BAR 3 scratch operands), and for ANY `target : Target`, symbolic `1 ≤ m ≤ 16`, `2 ≤ k ≤ 65535`, `1 ≤ nCols ≤ 65535`,
    finite fp16 `scaleBits`, row slice `m0` with `m0 * chunkSize ≤ maxU32Nat`, `totalM ≥ m`,
    legal matmul tiling (`f = ceilLog2 m`, `shPref ≤ shMax ≤ 4`, `coverMin nCols stripW 0 ≤ shMax`,
    `direct = (target.profile.directThreshold 0 shMax ≥ min 32 nCols)`), disjoint 64B-aligned L2
    staging bases within 2 MiB, and external-input BAR-bound surfaces `(surfA, surfB, surfY)` in `info`
    with `info.relocPatchOffsets = #[]`, `emitNeMatmulTask` emits a `TaskDesc` whose decoded task
    passes the REAL TCB verifier `Vane.Verify.verifyNeMatmulTaskMulti` with `.ok fp`,
    `fp.kind = .neMatmul`, `fp.engine = .ne`, `fp.isNeCompute = true`! -/
theorem emitNeMatmulTask_verifyNeMatmulTaskMulti_sound
    (target : Target) (m k nCols m0 totalM shPref shMax srcStageBase resStageBase totalWords : Nat)
    (scaleBits : UInt16)
    (aSlot bSlot ySlot : UInt8)
    (surfA surfB surfY : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hNoReloc : info.relocPatchOffsets = #[])
    (hM : 1 ≤ m ∧ m ≤ 16) (hTotalM : m ≤ totalM)
    (hK : 2 ≤ k ∧ k ≤ 65535) (hChunk64K : matmulChunkSize k ≤ maxKernelChunkBytes)
    (hN : 1 ≤ nCols ∧ nCols ≤ 65535)
    (hScale : f16IsFinite scaleBits = true)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hCover : coverMin nCols ((128 : Nat) >>> shPref) 0 ≤ shMax)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hKernOffU32 : m0 * matmulChunkSize k ≤ maxU32Nat)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarA : resolveBarTarget info aSlot = .ok (.surface surfA))
    (hBarB : resolveBarTarget info bSlot = .ok (.surface surfB))
    (hBarY : resolveBarTarget info ySlot = .ok (.surface surfY))
    (hADir : surfA.direction = .input)
    (hACap : m0 * matmulChunkSize k + m * matmulChunkSize k ≤ min surfA.span.toNat surfA.sect.size.toNat)
    (hBDir : surfB.direction = .input) (hBH : surfB.height.toNat = 1) (hBW : surfB.width.toNat = nCols)
    (hBCap : k * alignUp (2 * nCols) 64 ≤ min surfB.span.toNat surfB.sect.size.toNat)
    (hYDir : surfY.direction = .output) (hYH : surfY.height.toNat = 1) (hYW : surfY.width.toNat = nCols)
    (hYCap : m * alignUp (2 * nCols) 64 ≤ min surfY.span.toNat surfY.sect.size.toNat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let f := ceilLog2 m
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp nCols 8) (max stripW 32)
      let sz1 := k * chs
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 nCols
      let szRes := if direct then ((1 : Nat) <<< f) * 512 else m * chs
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase)) :
    let f := ceilLog2 m
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols)
    let mmPlan : MatmulTaskPlan := {
      tiling := { logNE := f, f := f, fat := 0, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := 1 },
      direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let shA : Shape4D := { n := 1, c := totalM, h := 1, w := k }
    let shB : Shape4D := { n := 1, c := k, h := 1, w := nCols }
    let shY : Shape4D := { n := 1, c := m, h := 1, w := nCols }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "matmul", logicalId := "matmul", opKind := "neMatmul",
        engine := .ne, isNeCompute := true,
        op := .neMatmul 1 m k nCols false false scaleBits m0 totalM,
        tilePlan := .neMatmul mmPlan, inputs := #[0, 1], output := 2, outShape := shY
      },
      src1Storage := .surface 1 .input bSlot 0 {} shB,
      src2Storage? := none,
      resStorage := .surface 2 .output ySlot 0 {} shY,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      kernStorage? := some (.surface 0 .input aSlot 0 {} shA)
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (f + 1) true true 0 none none = .ok hdr ∧
      verifyNeMatmulTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neMatmul ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  rcases (Bool.eq_false_or_eq_true (decide (target.profile.directThreshold 0 shMax ≥ min 32 nCols))).symm with hDirEq | hDirEq
  · rcases (Bool.eq_false_or_eq_true (decide (m * 1 > 1))).symm with hDynEq | hDynEq
    · exact emitNeMatmulTask_verifyNeMatmulTaskMulti_staged_nodyn target m k nCols m0 totalM shPref shMax
        srcStageBase resStageBase totalWords scaleBits aSlot bSlot ySlot surfA surfB surfY info payloadOff
        hTgt hNoReloc hM hTotalM hK hChunk64K hN hScale hSh hCover hWords hKernOffU32 hBar0 hBarA hBarB hBarY
        hADir hACap hBDir hBH hBW hBCap hYDir hYH hYW hYCap hSrcBase64 hResBase64 hL2Fit hDirEq hDynEq
    · exact emitNeMatmulTask_verifyNeMatmulTaskMulti_staged_dyn target m k nCols m0 totalM shPref shMax
        srcStageBase resStageBase totalWords scaleBits aSlot bSlot ySlot surfA surfB surfY info payloadOff
        hTgt hNoReloc hM hTotalM hK hChunk64K hN hScale hSh hCover hWords hKernOffU32 hBar0 hBarA hBarB hBarY
        hADir hACap hBDir hBH hBW hBCap hYDir hYH hYW hYCap hSrcBase64 hResBase64 hL2Fit hDirEq hDynEq
  · rcases (Bool.eq_false_or_eq_true (decide (m * 1 > 1))).symm with hDynEq | hDynEq
    · exact emitNeMatmulTask_verifyNeMatmulTaskMulti_direct_nodyn target m k nCols m0 totalM shPref shMax
        srcStageBase resStageBase totalWords scaleBits aSlot bSlot ySlot surfA surfB surfY info payloadOff
        hTgt hNoReloc hM hTotalM hK hChunk64K hN hScale hSh hCover hWords hKernOffU32 hBar0 hBarA hBarB hBarY
        hADir hACap hBDir hBH hBW hBCap hYDir hYH hYW hYCap hSrcBase64 hResBase64 hL2Fit hDirEq hDynEq
    · exact emitNeMatmulTask_verifyNeMatmulTaskMulti_direct_dyn target m k nCols m0 totalM shPref shMax
        srcStageBase resStageBase totalWords scaleBits aSlot bSlot ySlot surfA surfB surfY info payloadOff
        hTgt hNoReloc hM hTotalM hK hChunk64K hN hScale hSh hCover hWords hKernOffU32 hBar0 hBarA hBarB hBarY
        hADir hACap hBDir hBH hBW hBCap hYDir hYH hYW hYCap hSrcBase64 hResBase64 hL2Fit hDirEq hDynEq

end Vane.Proofs.C5WholePass
