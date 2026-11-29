import Vane.Proofs.Core.VerifyStages
import Vane.Proofs.Core.VerifyEval
import Vane.Proofs.Core.PeEmit

/-!
# The verifier accepts the unary PE task

`verifyPeTaskMulti_peUnary`: `Vane.Verify.verifyPeTaskMulti` accepts the single decoded task of
a program emitted for `abs` or `square` (`PeProgramEmitted`), for every legal tiling, direct or
staged, on both targets.

The proof evaluates the verifier in program order (`VerifyEval`) from facts that are each
established once: the register lookups of the task (`peUnary_regs`, from the key list of P1),
the acceptance lemmas of the shared helpers (`VerifyHelpers`, `VerifyStages`), and what the
verifier recomputes about the L2 layout (`peL2_fields`, `peL2_bounds`). Direct and staged
tilings run through the same evaluation: the staged block is looked up only when the result
port is staged, `abs` and `square` differ only in the value of `peOp`.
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
open Vane.Tiling
open Vane.Proofs.HwxRoundTrip

/-! ## The L2 layout as the verifier recomputes it -/

/-- The fields of a one-source L2 layout in terms of each other, in the form the verifier
    recomputes them. -/
theorem peL2_fields (target : Target) (d : TensorDims) (t : PeTiling) :
    let L := computePeL2Layout target d d none t
    L.row1 = 2 * min (alignUp d.w 8) (max (1 <<< t.k) 32) ∧ L.drow = L.row1 ∧ L.u1 = d.c * L.row1 ∧ L.du = L.u1 ∧
    L.size1 = (if d.h > 1 then t.tileHeight else 1) * L.u1 ∧ L.resBase = alignUp L.size1 dmaLineBytes ∧
    L.direct = vPeIsDirect target d.w t.k ∧
    L.resL2Bytes = (if L.direct = true then vPeDirectResBytes d.c L.row1 t.tileHeight else t.tileHeight * L.u1) ∧
    L.l2UseBytes = L.resBase + L.resL2Bytes := by
  rw [computePeL2Layout_oneSrc]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A direct tiling never has a strip narrower than the output with a width that is not a
    multiple of 32 pixels (the `[DL]` rule). -/
theorem vPeIsDirect_dl (target : Target) (w k : Nat) (h : vPeIsDirect target w k = true) :
    (decide (w > 1 <<< k) && ((1 <<< k) % 32 != 0)) = false := by
  rw [vPeIsDirect_def] at h
  cases hc : (decide (w > 1 <<< k) && ((1 <<< k) % 32 != 0))
  · rfl
  · simp [hc] at h

/-- The L2 accesses of a legal one-source tiling: source stage `[0, size1)` and result stage
    `[resBase, resBase + resL2Bytes)` are non-empty, aligned, inside the 2 MiB L2 and disjoint. -/
theorem peL2_bounds (target : Target) (d : TensorDims) (t : PeTiling)
    (hv : validatePeTiling target d d none t = .ok ()) :
    let L := computePeL2Layout target d d none t
    0 < L.size1 ∧ L.size1 ≤ 0x200000 ∧ L.resBase % 64 = 0 ∧ L.resBase < L.resBase + L.resL2Bytes ∧
      L.resBase + L.resL2Bytes ≤ 0x200000 ∧ L.size1 ≤ L.resBase := by
  obtain ⟨⟨hc1, _, hh1, _, hw1, _⟩, hk4, hk9, hth1, hth, hl2⟩ := (validatePeTiling_oneSrc_ok_iff target d t).mp hv
  obtain ⟨eRow, -, eU, -, eSz, eRb, -, eRes, eUse⟩ := peL2_fields target d t
  generalize computePeL2Layout target d d none t = L at hl2 eRow eU eSz eRb eRes eUse ⊢
  have hal8 := Vane.Proofs.alignUp_ge d.w 8
  have hrow : 0 < L.row1 := by rw [eRow]; omega
  have hu : 0 < L.u1 := eU ▸ Nat.mul_pos (by omega) hrow
  have hsz : 0 < L.size1 := eSz ▸ Nat.mul_pos (by split <;> omega) hu
  have hge := Vane.Proofs.alignUp_ge L.size1 dmaLineBytes
  have hdvd : alignUp L.size1 dmaLineBytes % 64 = 0 := alignUp_dvd_local L.size1 64 (by decide)
  have hres : 0 < L.resL2Bytes := by
    rw [eRes]
    split
    · have := Vane.Proofs.alignUp_ge (max 2048 (min (d.c * L.row1 * t.tileHeight) (4 * L.row1 * t.tileHeight))) 64
      rw [vPeDirectResBytes_def, vDmaLineBytes_def]
      omega
    · exact Nat.mul_pos (by omega) hu
  unfold l2CapacityBytes at hl2
  dsimp only
  omega
/-! ## Register lookups -/

/-- The addresses a unary PE task writes, in stream order. -/
def peUnaryAddrs (direct : Bool) : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH, regPeCommon, regPeTile, regTargetCfg,
    regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB,
    regResCfg, regResBase] ++
  (if direct then [] else [regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB]) ++
  [regPeOp, regSrc1DmaCfg, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt, regResDmaRowStride,
    regResDmaPlaneStride, regResFmt, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5,
    regSrc1BaseLo, regSrc1BaseHi, regResBaseLo, regResBaseHi, regSrc1Dep, regResDep]

/-- The value of `peOp` (`0x4500`) for a unary op. -/
def peUnaryOpWord : PeOp → UInt32
  | .square => peOpSquareValue
  | _ => peOpAbsValue

theorem peOpBlock_unaryWord (op : PeOp) (hop : op = .abs ∨ op = .square) :
    peOpBlock op = [{ byteAddr := regPeOp, value := peUnaryOpWord op }] := by
  rcases hop with rfl | rfl <;> rfl

theorem peUnaryWrites_addrs (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hop : op = .abs ∨ op = .square) :
    (peTaskWrites target op (.oneSrc d) t).map (·.1) = peUnaryAddrs (computePeL2Layout target d d none t).direct := by
  rw [peTaskWrites_addrs, peOpAddrs, peOpBlock_unaryWord op hop, PeGeom.oneSrc_l2]
  cases (computePeL2Layout target d d none t).direct <;> rfl

/-- The DMA, kernel-stage and output-stage writes of a one-source task, in address order. -/
def peUnaryDmaBlock (d : TensorDims) : List RegWrite :=
  peDmaCfg regSrc1DmaCfg ++ peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride d ++ peDmaFmt regSrc1Fmt ++
    peResDmaBlock d

section
variable {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray} {info : HwxInfo}
  {text : ByteArray} {task : DecodedTask} {nWords : Nat}

theorem peUnary_writes (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square) :
    task.writes.toList.map writeKey = peTaskWrites target op (.oneSrc d) t := by
  rw [h.writes, peWrites_oneSrc]
  rcases hop with rfl | rfl <;> rfl

theorem peUnary_regs (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square) :
    ∀ k ∈ peTaskWrites target op (.oneSrc d) t, vFindWrite task.writes k.1 = some (regAt task.writes k.1) ∧
      (regAt task.writes k.1).value = k.2.1 ∧ (regAt task.writes k.1).barSlot = k.2.2 :=
  regs_of_keys (peUnary_writes h hop) (peTaskWrites_nodup target op (.oneSrc d) t)

/-- The lookups of the BAR-tagged records. -/
theorem peUnary_barRegs (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hop : op = .abs ∨ op = .square) :
    ∀ k ∈ peBarKeys target (.oneSrc d) (computePeL2Layout target d d none t).direct,
      vFindWrite task.writes k.1 = some (regAt task.writes k.1) ∧
      (regAt task.writes k.1).value = k.2.1 ∧ (regAt task.writes k.1).barSlot = k.2.2 :=
  fun k hk => peUnary_regs h hop k (List.mem_append_right _ hk)

/-- The lookups of the DMA, kernel-stage and output-stage block. -/
theorem peUnary_dmaRegs (h : PeProgramEmitted target op d t hwx info text task nWords)
    (hop : op = .abs ∨ op = .square) :
    ∀ w ∈ peUnaryDmaBlock d, vFindWrite task.writes w.byteAddr = some (regAt task.writes w.byteAddr) ∧
      (regAt task.writes w.byteAddr).value = w.value ∧ (regAt task.writes w.byteAddr).barSlot = none :=
  fun w hw => peUnary_regs h hop (plainKey w) ((mem_peTaskWrites ..).mpr (by
    simp only [peUnaryDmaBlock, List.mem_append] at hw
    simp only [PeGeom.oneSrc_out, PeGeom.oneSrc_src1]
    rcases hw with ((hw | hw) | hw) | hw <;> simp [List.mem_map_of_mem (f := plainKey) hw]))

end

/-! ## Words and endpoints of the task -/

/-- The op word of `abs` and `square` is one of the two unary opcodes the verifier allows. -/
theorem peUnaryOpWord_legal (op : PeOp) :
    (peUnaryOpWord op != peOpAbsValue && peUnaryOpWord op != peOpSquareValue) = false := by
  cases op <;> rfl

/-- The fields of the result dependency word of task `0`. -/
theorem decode_peResDep (target : Target) (direct : Bool) :
    decodeFieldChecked resDepLayout (peResDepWord target direct) "code" = .ok (resDepCode target) ∧
    decodeFieldChecked resDepLayout (peResDepWord target direct) "task" = .ok 0 ∧
    decodeFieldChecked resDepLayout (peResDepWord target direct) "direct" = .ok (if direct then 1 else 0) := by
  cases target <;> cases direct <;> exact ⟨rfl, rfl, rfl⟩

/-- A base pair whose two words are zero and carry BAR slot `slot` resolves to offset `0`. -/
theorem vResolveBasePair_zero (info : HwxInfo) (ws : Array DecodedWrite) (lo hi : Nat) {slot : UInt8}
    {tgt : BarTarget}
    (hLo : vFindWrite ws lo = some (regAt ws lo) ∧ (regAt ws lo).value = 0 ∧ (regAt ws lo).barSlot = some slot)
    (hHi : vFindWrite ws hi = some (regAt ws hi) ∧ (regAt ws hi).value = 0 ∧ (regAt ws hi).barSlot = some slot)
    (hT : resolveBarTarget info slot = .ok tgt) (loName hiName msg : String) :
    vResolveBasePair info ws lo hi loName hiName msg = .ok (slot, tgt, 0, (regAt ws lo).payloadOffset) := by
  rw [vResolveBasePair_ok info ws lo hi loName hiName msg hLo.1 hHi.1 hLo.2.2 hHi.2.2 hT, hLo.2.1, hHi.2.1]
  rfl

/-- The DMA stride check on a surface with the `makeFp16Surface` layout of `d`, read or written
    whole from offset `0`. -/
theorem vVerifyDma_peSurface (ws : Array DecodedWrite) (d : TensorDims) (rowAddr planeAddr cap : Nat)
    (hRow : vFindWrite ws rowAddr = some (regAt ws rowAddr) ∧
      (regAt ws rowAddr).value = (alignUp (2 * d.w) dmaLineBytes).toUInt32 ∧ (regAt ws rowAddr).barSlot = none)
    (hPlane : vFindWrite ws planeAddr = some (regAt ws planeAddr) ∧
      (regAt ws planeAddr).value = (d.h * alignUp (2 * d.w) dmaLineBytes).toUInt32 ∧
      (regAt ws planeAddr).barSlot = none)
    (hc : 1 ≤ d.c) (hh : 1 ≤ d.h) (hw : 1 ≤ d.w) (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat)
    (hCap : surfSpan d ≤ cap) (isSurface : Bool) (rowName planeName dirLabel targetLabel msg : String) :
    vVerifyDmaStridesAndBounds ws d.c d.h d.w 0 cap isSurface rowAddr planeAddr rowName planeName dirLabel
      targetLabel msg =
        .ok (surfSpan d, classifyStridedWriteCoverage 1 1 d.c d.h d.w 0 0 0 (surfPlane d) (surfRow d)) := by
  have hge := Vane.Proofs.alignUp_ge (2 * d.w) dmaLineBytes
  have hRowLe : alignUp (2 * d.w) dmaLineBytes ≤ d.h * alignUp (2 * d.w) dmaLineBytes := Nat.le_mul_of_pos_left _ hh
  have hR : (regAt ws rowAddr).value.toNat = surfRow d := by
    rw [hRow.2.1]; exact u32_toNat_of_le _ (by omega)
  have hP : (regAt ws planeAddr).value.toNat = surfPlane d := by
    rw [hPlane.2.1]; exact u32_toNat_of_le _ hplane
  have hSpan : (d.c - 1) * surfPlane d + d.h * surfRow d = surfSpan d :=
    calc (d.c - 1) * surfPlane d + d.h * surfRow d = (d.c - 1 + 1) * surfPlane d := by
          rw [Nat.add_mul, Nat.one_mul]; rfl
      _ = surfSpan d := by rw [Nat.sub_add_cancel hc]; rfl
  rw [vVerifyDmaStridesAndBounds_ok ws d.c d.h d.w 0 cap isSurface rowAddr planeAddr rowName planeName dirLabel
    targetLabel msg hRow.1 hPlane.1 rfl (by rw [hR]; exact hge)
    (by rw [hR]; exact alignUp_dvd_local _ 64 (by decide)) (by rw [hR, hP]; exact Nat.le_refl _) hc hh hw
    (by rw [hR, hP, hSpan]; omega) (by rw [hR, hP]; simp [surfPlane]), hR, hP, hSpan]

/-! ## The task verifier -/

-- The unfolded verifier is one term of about 1,500 lines with deeply nested join points; `simp`
-- needs more than the default recursion depth to traverse it. No heartbeat limit is raised.
set_option maxRecDepth 8192 in
/-- **The PE task verifier accepts the emitted task**, for every legal tiling. -/
theorem verifyPeTaskMulti_peUnary {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray}
    {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square)
    (hv : validatePeTiling target d d none t = .ok ())
    (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat) :
    ∃ fp, verifyPeTaskMulti 1 false false info task = .ok fp := by
  obtain ⟨⟨hc1, hc, hh1, hh, hw1, hw⟩, hk4, hk9, hth1, hthh, -⟩ := (validatePeTiling_oneSrc_ok_iff target d t).mp hv
  obtain ⟨-, -, -, hth, -, hM5, hRow1, hU1, hRb, hDrow, hDu, -⟩ := peTask_ranges target d d none t hv
  replace hM5 : peTileM false t.k t.tileHeight ≤ 5 := hM5
  have hS := h.oneSrc (by rcases hop with rfl | rfl <;> rfl)
  generalize info.surfaces[0]! = sIn at hS
  generalize info.surfaces[1]! = sOut at hS
  obtain ⟨eRow, eDrow, eU, eDu, eSz, -, eDir, eRes, -⟩ := peL2_fields target d t
  obtain ⟨bSz0, bSz, bRbAl, bRes0, bUse, bDisj⟩ := peL2_bounds target d t hv
  have hAll := peUnary_regs h hop
  have hBar := peUnary_barRegs h hop
  have hDmaRegs := peUnary_dmaRegs h hop
  have hA := congrArg (List.map (·.1)) (peUnary_writes h hop)
  rw [List.map_map, peUnaryWrites_addrs target op d t hop] at hA
  generalize hL : computePeL2Layout target d d none t = L at *
  generalize hb : L.direct = b at *
  simp only [pe_blocks, peUnaryDmaBlock, Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] at hBar hDmaRegs
  obtain ⟨lo1, hi1, lo2, hi2, dep1, dep2⟩ := hBar
  obtain ⟨cfg1, r1, p1, f1, r2, p2, f2, ks, o0, o1, o2, o3, o4, o5⟩ := hDmaRegs
  have hCapIn : surfSpan d ≤ min sIn.span.toNat sIn.sect.size.toNat := by
    have := hS.input.span; have := UInt64.le_iff_toNat_le.mp hS.input.span_le_sect; omega
  have hCapOut : surfSpan d ≤ min sOut.span.toNat sOut.sect.size.toNat := by
    have := hS.output.span; have := UInt64.le_iff_toNat_le.mp hS.output.span_le_sect; omega
  have hHdr := fun msg => vVerifyTaskHeader9_pe target task nWords msg h.task_index h.header h.words_ge h.words_le
  have hDup := fun msg => vCheckNoDuplicateWrites_ok task.writes msg (by simpa [List.map_map] using h.addr_nodup)
  have hNone := fun a (ha : a ∉ peUnaryAddrs b) => find_none_of_keys hA ha
  have hOm := fun addrs reason msg (hh : ∀ p ∈ addrs.toList, p.1 ∉ peUnaryAddrs b) =>
    vCheckOmitted_ok task.writes addrs reason msg hA hh
  have hAllowed := fun allowed msg (hh : ∀ a ∈ peUnaryAddrs b, a ∈ allowed.toList) =>
    vCheckAllowedRegs_ok task.writes allowed msg hA hh
  have hDimW := fun name => decode_dim16 name d.w hw
  have hDimH := fun name => decode_dim16 name d.h hh
  have hDimT := fun name => decode_dim16 name t.tileHeight hth
  have hMode : decodeFieldChecked peCommonLayout peCommonOneSrcValue "mode" = .ok peCommonOneSrcValue := rfl
  have hTile := decode_peTile t.k (peTileM false t.k t.tileHeight) (by omega) (by omega)
  have hMeq : min (9 - t.k) (vCeilLog2 t.tileHeight) = peTileM false t.k t.tileHeight := rfl
  have U : ∀ n : Nat, n ≤ maxU32Nat → n.toUInt32.toNat = n := u32_toNat_of_le
  have hSrcCfg := fun msg pn pp => vDecodeSrcPortCfg_first "src1Cfg" msg pn pp (Or.inl rfl)
  have hResCfg := fun msg => vDecodeResPortCfg_single b msg
  have hBP1 := vResolveBasePair_zero info task.writes _ _ lo1 hi1 hS.bar_input
  have hBP2 := vResolveBasePair_zero info task.writes _ _ lo2 hi2 hS.bar_output
  have hSD := fun cn msg => vDecodeSrcDep_first info task.writes _ _ "src1Dep" cn msg (Or.inl rfl) h.bar_config
    dep1.1 dep1.2.2 dep1.2.1 cfg1.1 cfg1.2.1
  have hDma1 := fun isSurf rn pn dl tl msg => vVerifyDma_peSurface task.writes d _ _ _ r1 p1 hc1 hh1 hw1 hplane hCapIn
    isSurf rn pn dl tl msg
  have hDma2 := fun isSurf rn pn dl tl msg => vVerifyDma_peSurface task.writes d _ _ _ r2 p2 hc1 hh1 hw1 hplane hCapOut
    isSurf rn pn dl tl msg
  have hKs := fun msg => vVerifyKernelStageMulti_noKernel_last task.writes 0 msg ks.1 ks.2.1
  have hOut := fun msg => vVerifyOutputStageMulti_last task.writes msg o0.1 o0.2.1 o1.1 o1.2.1 o2.1 o2.2.1 o3.1 o3.2.1
    o4.1 o4.2.1 o5.1 o5.2.1
  have hL2 := fun msg => vCheckTaskL2Accesses_pair
    { lo := 0, hi := L.size1, isWrite := true, role := .src1Stage }
    { lo := L.resBase, hi := L.resBase + L.resL2Bytes, isWrite := true, role := .resStage } msg
    ⟨bSz0, bSz, rfl⟩ ⟨bRes0, bUse, bRbAl⟩ bDisj
  have hResD : b = true → vPeDirectResBytes d.c L.row1 t.tileHeight = L.resL2Bytes := fun hb' => by
    simp [eRes, hb']
  have hResS : b = false → t.tileHeight * L.u1 = L.resL2Bytes := fun hb' => by
    simp [eRes, hb']
  have hDL : b = true → (decide (d.w > 1 <<< t.k) && ((1 <<< t.k) % 32 != 0)) = false := fun hb' =>
    vPeIsDirect_dl target d.w t.k (eDir ▸ hb')
  obtain ⟨hRDc, hRDt, hRDd⟩ := decode_peResDep target b
  unfold l2CapacityBytes at hRow1 hU1 hRb
  cases b <;>
  · have hUnm := fun msg => vCheckNoUnmodelledDmaRegs_ok task.writes msg hA (by decide)
    simp only [pe_blocks, peOpBlock_unaryWord op hop, plainKey, hL, hb, List.forall_mem_cons, List.not_mem_nil,
      Bool.false_eq_true, ↓reduceIte, false_imp_iff, implies_true, and_true] at hAll
    unfold verifyPeTaskMulti
    simp (decide := true) (disch := decide) only [↓exceptBindHead, ↓reduceIte, h.info_target,
      h.task_index, hHdr, hDup, hUnm, hOm, hNone,
      beq_self_eq_true, bne_self_eq_false, Nat.zero_add, vRequireWrite_def, hAll, hDimW, hDimH, hDimT, hMode, pure,
      Except.pure,
      U d.w (by unfold maxU32Nat; omega), U d.h (by unfold maxU32Nat; omega), U d.c (by unfold maxU32Nat; omega),
      U t.tileHeight (by unfold maxU32Nat; omega), U t.k (by unfold maxU32Nat; omega),
      U (peTileM false t.k t.tileHeight) (by unfold maxU32Nat; omega), hTile, hMeq,
      U L.row1 (by unfold maxU32Nat; omega), U L.u1 (by unfold maxU32Nat; omega), U L.resBase (by unfold maxU32Nat; omega),
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true, or_self, false_and,
      show d.w ≠ 0 by omega, show d.h ≠ 0 by omega, show d.c ≠ 0 by omega, Nat.not_lt.2 hc, Nat.not_lt.2 hk4,
      Nat.not_lt.2 hk9, show t.tileHeight ≠ 0 by omega, Nat.not_lt.2 hthh, hSrcCfg, hResCfg,
      hBP1, hBP2, hS.input.direction, hS.input.n, hS.input.channels, hS.input.height, hS.input.width,
      hS.output.direction, hS.output.n, hS.output.channels, hS.output.height, hS.output.width, Nat.le_refl, decide_true,
      peUnaryOpWord_legal, eRow.symm, eDrow, eU.symm, eDu, eSz.symm, eDir.symm, hResD, hResS, hDL, hL2,
      hSD, hDma1, hDma2, hKs, hOut, hAllowed, hRDc, hRDt, hRDd, h.bar_config, Bool.true_and, Bool.false_and,
      Nat.lt_irrefl, Nat.sub_self, Nat.zero_mod, List.push_toArray, List.cons_append, List.nil_append,
      List.append_toArray, show UInt32.toNat 0 = 0 from rfl]
    exact ⟨_, rfl⟩

/-! ## The whole-program entry point -/

/-- A task that writes `peTile` and whose `peCommon` word is the one-source mode is classified as
    a PE op task. -/
theorem classifyTask_peOneSrc (task : DecodedTask) {wT wC : DecodedWrite}
    (hT : vFindWrite task.writes regPeTile = some wT) (hC : vFindWrite task.writes regPeCommon = some wC)
    (hV : wC.value = peCommonOneSrcValue) : classifyTask task = .peOp := by
  unfold classifyTask
  simp (decide := true) only [hT, hC, hV, Option.isSome_some, Bool.true_or, ↓reduceIte]

/-- **The verifier accepts the emitted program**: one PE task, no hazard pass (a single task),
    one verified task. -/
theorem verifyHwxTasks_peUnary {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray}
    {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target op d t hwx info text task nWords) (hop : op = .abs ∨ op = .square)
    (hv : validatePeTiling target d d none t = .ok ())
    (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat) :
    verifyHwxTasks hwx info (requireKnownTask := true) = .ok 1 := by
  obtain ⟨fp, hfp⟩ := verifyPeTaskMulti_peUnary h hop hv hplane
  have hT := peUnary_regs h hop (regPeTile, t.k.toUInt32 ||| (peTileM false t.k t.tileHeight).toUInt32 <<< 4, none)
    (by simp [mem_peTaskWrites, peDimsBlock])
  have hC := peUnary_regs h hop (regPeCommon, peCommonOneSrcValue, none)
    (by simp [mem_peTaskWrites, peDimsBlock])
  have hCls := classifyTask_peOneSrc task hT.1 hC.1 hC.2.1
  unfold verifyHwxTasks verifyHwxTasksSummary
  simp (decide := true) only [↓exceptBindHead, ↓reduceIte, h.text_slice, h.decoded, h.no_kernel, hCls, hfp, pure,
    Except.pure, List.size_toArray, List.length_cons, List.length_nil, vMaxTasks_def, List.forIn_toArray,
    List.forIn_cons, List.forIn_nil]
  rfl

end Vane.Proofs.Core
