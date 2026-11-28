import Vane.Proofs.C5TaskEmitDefs

/-!
# Sub-Milestone C5b — Section 3.3: `emitNeConvTask` → `verifyConvTaskMulti` Soundness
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

-- ----------------------------------------------------------------------------
-- 3.3 Task-Level Emitter 3: `emitNeConvTask` → `Vane.Verify.verifyConvTaskMulti`
-- ----------------------------------------------------------------------------

/-- Fast helper: when `writes` contains no chunk registers for slots `1..15`,
    `findDecodedWrite` returns `none` for every `regChunkSlot/Offset/Size s` (`1 ≤ s < 16`). -/
private theorem c5_findDecodedWrite_none_of_not_mem (writes : Array DecodedWrite) (addr : Nat)
    (hNot : (writes.toList.map (·.byteAddr)).all (fun a => a != addr) = true) :
    writes.find? (fun w => w.byteAddr == addr) = none := by
  have hAux : ∀ (ls : List DecodedWrite), (ls.map (·.byteAddr)).all (fun a => a != addr) = true →
      ls.find? (fun w => w.byteAddr == addr) = none := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons w tl ih =>
      intro h
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
      have hF : (w.byteAddr == addr) = false := beq_false_of_ne h.1
      simp only [List.find?_cons, hF]; exact ih h.2
  rw [← Array.find?_toList]; exact hAux writes.toList hNot

/-- Fast helper for Conv's 15 inactive chunk slots `s ∈ 1..15` (single-task `isFirst = true`). -/
private theorem c5_conv_chunkLoop_inactive_ok (writes : Array DecodedWrite)
    (expMap : Array (Option (Array (Nat × Nat))))
    (hNoSlot : ∀ s, 1 ≤ s → s < 16 →
      writes.find? (fun w => w.byteAddr == regChunkSlot s) = none ∧
      writes.find? (fun w => w.byteAddr == regChunkOffset s) = none ∧
      writes.find? (fun w => w.byteAddr == regChunkSize s) = none)
    (hExpNone : ∀ s, 1 ≤ s → s < 16 → (if h : s < expMap.size then expMap[s] else none) = none)
    {body : Nat → Array VerifiedDramAccess × Nat → Except String (ForInStep (Array VerifiedDramAccess × Nat))}
    (hBody : ∀ s st, 1 ≤ s → s < 16 →
      writes.find? (fun w => w.byteAddr == regChunkSlot s) = none →
      writes.find? (fun w => w.byteAddr == regChunkOffset s) = none →
      writes.find? (fun w => w.byteAddr == regChunkSize s) = none →
      (if h : s < expMap.size then expMap[s] else none) = none →
      body s st = .ok (.yield st))
    (st : Array VerifiedDramAccess × Nat) :
    forIn (m := Except String) (List.range' 1 15) st body = .ok st := by
  have hGen : ∀ (len start : Nat), 1 ≤ start → start + len ≤ 16 →
      forIn (m := Except String) (List.range' start len) st body = .ok st := by
    intro len; induction len with
    | zero => intro _ _ _; rfl
    | succ l ih =>
      intro start h1 h2
      have ⟨hs1, hs2, hs3⟩ := hNoSlot start h1 (by omega)
      have he := hExpNone start h1 (by omega)
      simp only [List.range', List.forIn_cons, hBody start st h1 (by omega) hs1 hs2 hs3 he, bind, Except.bind]
      exact ih (start + 1) (by omega) (by omega)
  exact hGen 15 1 (by omega) (by omega)

/-- Fast helper for Conv's `allowedConvRegs` loop over `s ∈ 1..15` (single-task `isFirst = true`). -/
private theorem c5_conv_allowedLoop_inactive (writes : Array DecodedWrite)
    (expMap : Array (Option (Array (Nat × Nat))))
    (hNoSlot : ∀ s, 1 ≤ s → s < 16 → writes.find? (fun w => w.byteAddr == regChunkSlot s) = none)
    (hExpNone : ∀ s, 1 ≤ s → s < 16 → (if h : s < expMap.size then expMap[s] else none) = none)
    (acc : Array Nat) :
    forIn (m := Except String) (List.range' 1 15) acc (fun s r =>
      if h : s < expMap.size then
        if expMap[s].isSome then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
        else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
        else pure (.yield r)
      else pure (.yield r)) = .ok acc := by
  have hGen : ∀ (len start : Nat), 1 ≤ start → start + len ≤ 16 →
      forIn (m := Except String) (List.range' start len) acc (fun s r =>
        if h : s < expMap.size then
          if expMap[s].isSome then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
          else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
          else pure (.yield r)
        else pure (.yield r)) = .ok acc := by
    intro len; induction len with
    | zero => intro _ _ _; rfl
    | succ l ih =>
      intro start h1 h2
      simp only [List.range', List.forIn_cons]
      have he := hExpNone start h1 (by omega)
      have hs := hNoSlot start h1 (by omega)
      by_cases hlt : start < expMap.size
      · simp only [hlt, ↓reduceDIte] at he ⊢
        simp only [he, hs, Option.isSome_none, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure, bind, Except.bind]
        exact ih (start + 1) (by omega) (by omega)
      · simp only [hlt, ↓reduceDIte, pure, Except.pure, bind, Except.bind]
        exact ih (start + 1) (by omega) (by omega)
  exact hGen 15 1 (by omega) (by omega)

private def c5_vGroupBlocks0 (cout ocg : Nat) : Array (Nat × Nat) := Id.run do
  let groups := (1 : Nat) <<< 0
  let blk := (1 : Nat) <<< ocg
  let round := groups * blk
  let full := cout / round
  let rem := cout % round
  let mut blocks : Array (Nat × Nat) := Array.mkEmpty (full + 1)
  for r in [:full] do
    blocks := blocks.push (r * round + 0 * blk, blk)
  if rem > 0 then
    let base := rem / groups
    let extra := rem % groups
    let lastSize := base + (if 0 < extra then 1 else 0)
    let lastStart := 0 * base + min 0 extra
    if lastSize > 0 then
      blocks := blocks.push (full * round + lastStart, lastSize)
  return blocks

private theorem c5_vGroupBlocks0_props (cout ocg : Nat) (hCout : 1 ≤ cout) :
    (!(c5_vGroupBlocks0 cout ocg).isEmpty) = true ∧
    (c5_vGroupBlocks0 cout ocg).foldl (fun acc (_, n) => acc + n) 0 = cout := by
  let blk := (1 : Nat) <<< ocg
  let full := cout / blk
  let rem := cout % blk
  have hBlkPos : blk > 0 := by dsimp only [blk]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
  have hRoundEq : (1 <<< 0) * blk = blk := by simp
  have hDivMod : full * blk + rem = cout := by
    have := Nat.div_add_mod cout blk; dsimp only [full, rem]; rw [Nat.mul_comm] at this; exact this
  have hLoop := c5_array_foldl_push_sum full blk (Array.mkEmpty (full + 1))
  have hEmptySz : (Array.mkEmpty (α := Nat × Nat) (full + 1)).size = 0 := rfl
  have hEmptySum : (Array.mkEmpty (α := Nat × Nat) (full + 1)).foldl (fun acc (_, sz) => acc + sz) 0 = 0 := rfl
  have hEq : c5_vGroupBlocks0 cout ocg =
      (let bs0 := Id.run do
        let mut bs : Array (Nat × Nat) := Array.mkEmpty (full + 1)
        for r in [:full] do
          bs := bs.push (r * blk, blk)
        return bs
       if rem > 0 then bs0.push (full * blk, rem) else bs0) := by
    unfold c5_vGroupBlocks0
    have h1 : (1 : Nat) <<< 0 = 1 := rfl
    by_cases hRem : rem > 0
    · simp only [h1, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.div_one, Nat.mod_one,
        show ¬ (0 < 0) by decide, ↓reduceIte, Nat.min_self, hRem, blk, full, rem, Id.run]
      rfl
    · simp only [h1, Nat.one_mul, Nat.zero_mul, Nat.add_zero, hRem, ↓reduceIte, blk, full, rem, Id.run]
  rw [hEq]
  by_cases hRem : rem > 0
  · simp only [hRem, ↓reduceIte]
    refine ⟨by simp [Array.isEmpty], ?_⟩
    rw [Array.foldl_push, hLoop.2, hEmptySum, Nat.zero_add]; exact hDivMod
  · simp only [hRem, ↓reduceIte]
    have hFullPos : full > 0 := Nat.pos_of_ne_zero fun hf0 => by
      rw [hf0, Nat.zero_mul] at hDivMod; omega
    refine ⟨?_, ?_⟩
    · simp only [Array.isEmpty, hLoop.1, hEmptySz, Nat.zero_add]; simp [show full ≠ 0 by omega]
    · rw [hLoop.2, hEmptySum, Nat.zero_add]; omega

/-- Generic: a `forIn` loop whose body always yields its accumulator unchanged returns it. -/
private theorem c5_conv_forIn_const {β : Type} (l : List Nat) (init : β)
    (f : Nat → β → Except String (ForInStep β))
    (hf : ∀ s ∈ l, ∀ b, f s b = .ok (.yield b)) : forIn l init f = .ok init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    rw [List.forIn_cons, hf a (List.mem_cons_self) init]
    exact ih init (fun s hs b => hf s (List.mem_cons_of_mem a hs) b)

private theorem c5cv_ite_ft {α : Type} (a b : α) : (if false = true then a else b) = b := rfl
private theorem c5cv_ite_tt {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem c5cv_beq00 : ((0 : Nat) == 0) = true := rfl
private theorem c5cv_beq01 : ((0 : Nat) + 1 == 1) = true := rfl
private theorem c5cv_dd : (Conv3x3Mode.dense == Conv3x3Mode.dense) = true := rfl
private theorem c5cv_ddw : (Conv3x3Mode.dense == Conv3x3Mode.depthwise) = false := rfl
private theorem c5cv_effMode (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).effMode = .dense := rfl
private theorem c5cv_isSparse (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).isSparse = false := rfl
private theorem c5cv_winReg (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).winReg = w := rfl
private theorem c5cv_hinReg (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).hinReg = h := rfl
private theorem c5cv_outW (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).outW = w := rfl
private theorem c5cv_outH (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).outH = h := rfl
private theorem c5cv_padLeft (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).padLeft = 0 := rfl
private theorem c5cv_padTop (h w cin cout : Nat) : ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec).padTop = 0 := rfl
private theorem c5cv_wide (target : Target) (h w cin cout ocg shPref shMax th : Nat) :
    computeWide3x3Conv target ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = false := rfl
private theorem c5cv_effOcg (h w cin cout ocg shPref shMax th : Nat) : effOcgConv ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = ocg := rfl
private theorem c5cv_wu (ocg shPref shMax th : Nat) : Tiling.wu ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = 0 := rfl
private theorem c5cv_chs (h w cin cout ocg shPref shMax th : Nat) : chsBytesConv ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = 2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32) := rfl
private theorem c5cv_srcRow (h w cin cout ocg shPref shMax th : Nat) :
    srcRowStrideConv ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = cin * (2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32)) := rfl
private theorem c5cv_dchs (h w cin cout ocg shPref shMax th : Nat) : dchsBytesConv ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = 2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32) := rfl
private theorem c5cv_resRow (h w cin cout ocg shPref shMax th : Nat) :
    resRowStrideConv ({ kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same } : ConvSpec) ({ logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th } : Tiling) = cout * (2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32)) := rfl

/-- The real `emitNeConvTask` 16-slot chunk loop on a single chunk at slot `0` (first task). -/
private theorem c5cv_chunkLoop (chunkSize : Nat) (wSlotOn wSlotOff : UInt32) (init : Array RegWrite)
    (hChunk : chunkSize ≤ maxU32Nat) :
    forIn (m := Except String) ([:16] : Std.Legacy.Range) init (fun s acc =>
      match (#[{ slot := 0, offset := 0, size := chunkSize }] : Array KernelChunkSlot).find? (fun cs => cs.slot == s) with
      | some cs => do
        let a ← natToU32Checked cs.offset s!"chunkOffset[{s}]"
        let b ← natToU32Checked cs.size s!"chunkSize[{s}]"
        pure (ForInStep.yield (acc ++ #[{ byteAddr := regChunkSlot s, value := wSlotOn },
          { byteAddr := regChunkOffset s, value := a }, { byteAddr := regChunkSize s, value := b }]))
      | none =>
        if (!true) = true then pure (ForInStep.yield (acc.push { byteAddr := regChunkSlot s, value := wSlotOff }))
        else pure (ForInStep.yield acc)) =
    .ok (init ++ #[{ byteAddr := regChunkSlot 0, value := wSlotOn },
          { byteAddr := regChunkOffset 0, value := 0 }, { byteAddr := regChunkSize 0, value := chunkSize.toUInt32 }]) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  show forIn (List.range' 0 16) init _ = _
  rw [show List.range' 0 16 = 0 :: List.range' 1 15 from rfl, List.forIn_cons]
  have h0 : natToU32Checked 0 "chunkOffset[0]" = .ok 0 := by
    rw [c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega)]; rfl
  simp only [show (#[{ slot := 0, offset := 0, size := chunkSize }] : Array KernelChunkSlot).find? (fun cs => cs.slot == 0)
      = some { slot := 0, offset := 0, size := chunkSize } from rfl]
  refine c5_bind_ok (c5_bind_ok h0 (c5_bind_ok (c5_natToU32Checked_ok chunkSize _ hChunk) rfl)) ?_
  refine c5_conv_forIn_const _ _ _ ?_
  intro s hs b
  have hs1 : 1 ≤ s := (List.mem_range'_1.mp hs).1
  have hFind : (#[{ slot := 0, offset := 0, size := chunkSize }] : Array KernelChunkSlot).find? (fun cs => cs.slot == s)
      = none := by
    have hne : (0 : Nat) ≠ s := by omega
    simp [Array.find?, hne]
  simp only [hFind]
  rfl

set_option maxHeartbeats 400000 in
/-- Fast step-by-step evaluation of the real `emitNeConvTask` on a single-task 1×1 dense fp16
    surface→surface convolution (direct or staged result), producing the exact `TaskDesc`. -/
private theorem emitNeConvTask_conv1x1_eval
    (target : Target) (h w cin cout ocg shPref shMax th : Nat)
    (srcStageBase resStageBase kernelBaseOff chunkSize : Nat)
    (act : ConvActivation) (biasInKernel direct : Bool) (kSlot inSlot outSlot : UInt8)
    (wWin wHin wWout wHout wConvCfg wTH wNeCfg wNeOp wNeScale wNeCom wNeTile wSrc1Cfg wResCfg wKS
      wSrc1Dep wResDep wSlotOn wSlotOff wOut2 : UInt32)
    (hCout1 : cout ≠ 1)
    (hWU32 : w ≤ maxU32Nat) (hHU32 : h ≤ maxU32Nat) (hCinU32 : cin ≤ maxU32Nat) (hCoutU32 : cout ≤ maxU32Nat)
    (hThU32 : th ≤ maxU32Nat) (hSrcU32 : srcStageBase ≤ maxU32Nat) (hResU32 : resStageBase ≤ maxU32Nat)
    (hChsU32 : 2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32) ≤ maxU32Nat)
    (hSrcRowU32 : cin * (2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32)) ≤ maxU32Nat)
    (hDchsU32 : !direct = true → 2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32) ≤ maxU32Nat)
    (hResRowU32 : !direct = true → cout * (2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32)) ≤ maxU32Nat)
    (hKernBaseU32 : kernelBaseOff ≤ maxU32Nat) (hChunkU32 : chunkSize ≤ maxU32Nat)
    (hDmaRowU32 : alignUp (2 * w) 64 ≤ maxU32Nat) (hDmaU32 : h * alignUp (2 * w) 64 ≤ maxU32Nat)
    (hWinE : encodeWord (dim16Layout "Win") #[("val", w.toUInt32)] = .ok wWin)
    (hHinE : encodeWord (dim16Layout "Hin") #[("val", h.toUInt32)] = .ok wHin)
    (hWoutE : encodeWord (dim16Layout "Wout") #[("val", w.toUInt32)] = .ok wWout)
    (hHoutE : encodeWord (dim16Layout "Hout") #[("val", h.toUInt32)] = .ok wHout)
    (hConvE : encodeWord convCfgLayout
      #[("kw", 1), ("kh", 1), ("sx", 1), ("sy", 1), ("pl", 0), ("pt", 0), ("hx", 1), ("vy", 1)] = .ok wConvCfg)
    (hTHE : encodeWord (dim16Layout "TH") #[("val", th.toUInt32)] = .ok wTH)
    (hNeCfgE : encodeWord (neCfgLayout target) #[("sparse", 0)] = .ok wNeCfg)
    (hNeOpE : encodeWord neOpLayout #[
        ("biasInKernel", if biasInKernel then 1 else 0),
        ("relu", if act.isRelu then 1 else 0), ("lut", 0)] = .ok wNeOp)
    (hNeScaleE : encodeWord neScaleLayout #[("val", fp16OneBits)] = .ok wNeScale)
    (hNeComE : encodeNeConvCommonWord shPref shMax 0 0 = .ok wNeCom)
    (hNeTileE : encodeNeConvTileWord ocg 0 0 = .ok wNeTile)
    (hSrc1CfgE : encodeSrcPortCfgMulti "src1Cfg" true false false false false false = .ok wSrc1Cfg)
    (hResCfgE : encodeResPortCfgMulti true false direct = .ok wResCfg)
    (hKSE : encodeKernelStageMulti 0 true false = .ok wKS)
    (hSrc1DepE : encodeSrcDepMulti "src1Dep" 0 0 0 = .ok wSrc1Dep)
    (hResDepE : encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok wResDep)
    (hSlotOnE : encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 0)] = .ok wSlotOn)
    (hSlotOffE : encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", 0)] = .ok wSlotOff)
    (hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]) :
    let chs := 2 * min (alignUp w 8) (max ((128 : Nat) >>> shPref) 32)
    let srcRow := cin * chs
    let resRow := cout * chs
    let sh : ConvSpec := {
      kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same
    }
    let t : Tiling := {
      logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let cp : ConvTaskPlan := {
      shape := sh, tiling := t, direct := direct,
      srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let packed : PackedKernel := {
      bytes := ByteArray.empty, slots := #[{ slot := 0, offset := 0, size := chunkSize }],
      biasInKernel := biasInKernel, scalarBiasBits := 0, lutPayload := none
    }
    let shIn4 : Shape4D := { n := 1, c := cin, h := h, w := w }
    let shOut4 : Shape4D := { n := 1, c := cout, h := h, w := w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "conv1x1", logicalId := "conv1x1", opKind := "neConv",
        engine := .ne, isNeCompute := true,
        op := .neConv 1 1 1 1 .same .dense cin cout (.fp16 ByteArray.empty) none act none 0 "conv",
        tilePlan := .neConv cp none biasInKernel, inputs := #[0], output := 1, outShape := shOut4
      },
      src1Storage := .surface 0 .input inSlot 0 {} shIn4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} shOut4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      packedKernel? := some packed, packedQuantKernel? := none, kernelBaseOff := kernelBaseOff
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    emitNeConvTask target 1 kSlot pt sync act cp = .ok {
      taskId := 0, logNE := 0, eneOverride := some 1, isFirst := true, isLast := true, liveL2Mask := 0,
      plainWrites :=
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
           { byteAddr := regCin, value := cin.toUInt32 },
           { byteAddr := regWout, value := wWout }, { byteAddr := regHout, value := wHout },
           { byteAddr := regCout, value := cout.toUInt32 },
           { byteAddr := regBatchN, value := 1 }, { byteAddr := regConvCfg, value := wConvCfg },
           { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
           { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
           { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
           { byteAddr := regNeCfg, value := wNeCfg }, { byteAddr := regNeOp, value := wNeOp },
           { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS },
           { byteAddr := regSrc2Cfg, value := src2CfgValue },
           { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
           { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
           { byteAddr := regSrc1RowStride, value := srcRow.toUInt32 },
           { byteAddr := regSrc1RowBytesA, value := srcRow.toUInt32 },
           { byteAddr := regSrc1RowBytesB, value := srcRow.toUInt32 },
           { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
           { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
           { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
           { byteAddr := regResBase, value := resStageBase.toUInt32 },
           { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
           { byteAddr := regResFmt, value := resFmtWordP1 }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := chs.toUInt32 },
             { byteAddr := regResRowStride, value := resRow.toUInt32 },
             { byteAddr := regResRowBytesA, value := resRow.toUInt32 },
             { byteAddr := regResRowBytesB, value := resRow.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regChunkSlot 0, value := wSlotOn },
           { byteAddr := regChunkOffset 0, value := 0 },
           { byteAddr := regChunkSize 0, value := chunkSize.toUInt32 },
           { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
      barWrites := #[
        { baseByteAddr := regKernelBaseLo, barSlot := kSlot, values := #[kernelBaseOff.toUInt32, 0] },
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
      kernelRelocs := #[{ barRecIndex := 0, payloadWordIndex := 0 }]
    } := by
  intro chs srcRow resRow sh t cp packed shIn4 shOut4 pt sync
  have h0U32 : (0 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h1U32 : (1 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h0Chk : ∀ lbl, natToU32Checked 0 lbl = .ok 0 := fun lbl => by
    rw [c5_natToU32Checked_ok 0 lbl h0U32]; rfl
  have h1Chk : ∀ lbl, natToU32Checked 1 lbl = .ok 1 := fun lbl => by
    rw [c5_natToU32Checked_ok 1 lbl h1U32]; rfl
  have hNotCout1 : (cout == 1) = false := beq_false_of_ne hCout1
  unfold emitNeConvTask
  dsimp (config := { decide := true }) only [pt, cp, sh, t, packed, sync, shIn4, shOut4, surfaceDmaWindow,
    c5cv_ite_ft, c5cv_ite_tt, c5cv_beq00, c5cv_beq01, c5cv_dd, c5cv_ddw, c5cv_effMode, c5cv_isSparse, c5cv_winReg, c5cv_hinReg,
    c5cv_outW, c5cv_outH, c5cv_padLeft, c5cv_padTop, c5cv_wide, c5cv_effOcg, c5cv_wu, c5cv_chs, c5cv_srcRow,
    c5cv_dchs, c5cv_resRow, Option.isSome_none, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.not_false, Bool.and_true]
  refine c5_bind_ok (h0Chk "taskId") ?_
  refine c5_bind_ok hSrc1CfgE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok w "Win" hWU32) ?_
  refine c5_bind_ok hWinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok h "Hin" hHU32) ?_
  refine c5_bind_ok hHinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok cin "Cin" hCinU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok w "Wout" hWU32) ?_
  refine c5_bind_ok hWoutE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok h "Hout" hHU32) ?_
  refine c5_bind_ok hHoutE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok cout "Cout" hCoutU32) ?_
  refine c5_bind_ok (h1Chk "kw") (c5_bind_ok (h1Chk "kh") (c5_bind_ok (h1Chk "sx") (c5_bind_ok (h1Chk "sy")
    (c5_bind_ok (h0Chk "pl") (c5_bind_ok (h0Chk "pt") ?_)))))
  refine c5_bind_ok hConvE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok th "TH" hThU32) ?_
  refine c5_bind_ok hTHE ?_
  refine c5_bind_ok hNeCfgE ?_
  refine c5_bind_ok hNeOpE ?_
  refine c5_bind_ok hNeScaleE ?_
  refine c5_if_neg_ok (by simp [hNotCout1]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok hNeComE ?_
  refine c5_bind_ok hNeTileE ?_
  refine c5_bind_ok hResCfgE ?_
  refine c5_bind_ok hKSE ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok kernelBaseOff "kernelBaseLo" hKernBaseU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok chs "src1ChanStride" hChsU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok srcRow "src1RowStride" hSrcRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok srcRow "src1RowBytesA" hSrcRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok srcRow "src1RowBytesB" hSrcRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * w) 64) "src1DmaRowStride" hDmaRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok (h * alignUp (2 * w) 64) "src1DmaPlaneStride" hDmaU32) ?_
  refine c5_bind_ok hSrc1DepE ?_
  refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "src1BaseLo") ?_
  refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * w) 64) "resDmaRowStride" hDmaRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok (h * alignUp (2 * w) 64) "resDmaPlaneStride" hDmaU32) ?_
  cases direct
  · refine c5_if_pos_ok rfl ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resRow "resRowBytes" (hResRowU32 rfl)) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok chs "resChanStride" (hDchsU32 rfl)) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resRow "resRowStride" (hResRowU32 rfl)) ?_
    refine c5_bind_ok hResDepE ?_
    refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
    refine c5_bind_ok hSlotOnE ?_
    refine c5_bind_ok hSlotOffE ?_
    refine c5_bind_ok (c5cv_chunkLoop chunkSize wSlotOn wSlotOff _ hChunkU32) ?_
    refine c5_bind_ok hOutWritesE ?_
    apply congrArg Except.ok
    simp only [Bool.not_false, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    constructor
    · apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
    · rfl
  · refine c5_if_neg_ok (by decide) ?_
    refine c5_bind_ok hResDepE ?_
    refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
    refine c5_bind_ok hSlotOnE ?_
    refine c5_bind_ok hSlotOffE ?_
    refine c5_bind_ok (c5cv_chunkLoop chunkSize wSlotOn wSlotOff _ hChunkU32) ?_
    refine c5_bind_ok hOutWritesE ?_
    apply congrArg Except.ok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    constructor
    · apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
    · rfl

set_option maxHeartbeats 800000 in
private theorem emitNeConvTask_verifyConvTaskMulti_direct
    (target : Target) (h w cin cout ocg shPref shMax th : Nat)
    (srcStageBase resStageBase kernelBaseOff chunkSize totalWords : Nat)
    (act : ConvActivation) (biasInKernel : Bool)
    (kSlot inSlot outSlot : UInt8)
    (kSec : SectionInfo) (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hH : 1 ≤ h ∧ h ≤ 65535) (hW : 1 ≤ w ∧ w ≤ 65535)
    (hCin : 1 ≤ cin ∧ cin ≤ 65535)
    (hOcg : ocg ≤ 4)
    (hCout : 2 ≤ cout ∧ cout ≤ target.profile.conv1x1MaxCout 0 ocg)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hTh : 1 ≤ th ∧ th ≤ h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarK : resolveBarTarget info kSlot = .ok (.kernel kSec))
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hReloc : info.relocPatchOffsets.contains (payloadOff regKernelBaseLo).toUInt32 = true)
    (hKernBaseU32 : kernelBaseOff ≤ maxU32Nat)
    (hChunk : chunkSize > 0 ∧ chunkSize % 64 = 0 ∧ chunkSize ≤ maxKernelChunkBytes ∧
      alignUp (2 * cout * (cin + (if biasInKernel then 1 else 0))) 64 ≤ chunkSize ∧
      kernelBaseOff + chunkSize ≤ kSec.size.toNat)
    (hInDir : inSurf.direction = .input) (hInN : inSurf.n = 1)
    (hInC : cin ≤ inSurf.channels.toNat) (hInH : h ≤ inSurf.height.toNat ∧ inSurf.height.toNat ≤ 65535)
    (hInW : inSurf.width.toNat = w)
    (hOutDir : outSurf.direction = .output) (hOutN : outSurf.n = 1)
    (hOutC : cout ≤ outSurf.channels.toNat) (hOutH : h ≤ outSurf.height.toNat)
    (hOutW : outSurf.width.toNat = w)
    (hInCap : cin * (h * alignUp (2 * w) 64) ≤ min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutCap : cout * (h * alignUp (2 * w) 64) ≤ min outSurf.span.toNat outSurf.sect.size.toNat)
    (hDmaU32 : h * alignUp (2 * w) 64 ≤ maxU32Nat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp w 8) (max stripW 32)
      let srcRow := cin * chs
      let sz1 := th * srcRow
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 w
      let dchs := 2 * min (alignUp w 8) (max stripW 32)
      let resRow := cout * dchs
      let szRes := if direct then ((1 : Nat) <<< ocg) * 512 else th * resRow
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold 0 shMax ≥ min 32 w) = true) :
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 w)
    let sh : ConvSpec := {
      kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same
    }
    let t : Tiling := {
      logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let cp : ConvTaskPlan := {
      shape := sh, tiling := t, direct := direct,
      srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let packed : PackedKernel := {
      bytes := ByteArray.empty, slots := #[{ slot := 0, offset := 0, size := chunkSize }],
      biasInKernel := biasInKernel, scalarBiasBits := 0, lutPayload := none
    }
    let shIn4 : Shape4D := { n := 1, c := cin, h := h, w := w }
    let shOut4 : Shape4D := { n := 1, c := cout, h := h, w := w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "conv1x1", logicalId := "conv1x1", opKind := "neConv",
        engine := .ne, isNeCompute := true,
        op := .neConv 1 1 1 1 .same .dense cin cout (.fp16 ByteArray.empty) none act none 0 "conv",
        tilePlan := .neConv cp none biasInKernel, inputs := #[0], output := 1, outShape := shOut4
      },
      src1Storage := .surface 0 .input inSlot 0 {} shIn4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} shOut4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      packedKernel? := some packed, packedQuantKernel? := none, kernelBaseOff := kernelBaseOff
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeConvTask target 1 kSlot pt sync act cp = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 1 true true 0 none none = .ok hdr ∧
      verifyConvTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neConv ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  intro direct sh t cp packed shIn4 shOut4 pt sync
  let stripW := (128 : Nat) >>> shPref
  let chs := 2 * min (alignUp w 8) (max stripW 32)
  let srcRow := cin * chs
  let sz1 := th * srcRow
  let dchs := 2 * min (alignUp w 8) (max stripW 32)
  let resRow := cout * dchs
  let szRes := if direct then ((1 : Nat) <<< ocg) * 512 else th * resRow
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds 0 shPref (by omega) (by omega)
  have hCoutU16 : cout ≤ 65535 := by
    have hmax := hCout.2; cases target <;> simp [Target.profile, TargetProfile.conv1x1MaxCout] at hmax
    · have : ocg = 0 ∨ ocg = 1 ∨ ocg = 2 ∨ ocg = 3 ∨ ocg = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    · have : ocg = 0 ∨ ocg = 1 ∨ ocg = 2 ∨ ocg = 3 ∨ ocg = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have hChsPos : chs > 0 := by dsimp only [chs]; have := c5_alignUp_8_ge w; omega
  have hDchsPos : dchs > 0 := by dsimp only [dchs]; have := c5_alignUp_8_ge w; omega
  have hSrcRowPos : srcRow > 0 := Nat.mul_pos (by omega) hChsPos
  have hResRowPos : resRow > 0 := Nat.mul_pos (by omega) hDchsPos
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hSrcRowPos
  have hDirResPos : ((1 : Nat) <<< ocg) * 512 > 0 := by
    have hpow : 0 < (1 : Nat) <<< ocg := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, chs, srcRow, sz1, dchs, resRow, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hSrcRowLe : srcRow ≤ sz1 := Nat.le_mul_of_pos_left srcRow (by omega)
  have hSrcRowU32 : srcRow ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hChsLe : chs ≤ srcRow := Nat.le_mul_of_pos_left chs (by omega)
  have hChsU32 : chs ≤ maxU32Nat := by omega
  have hChunkU32 : chunkSize ≤ maxU32Nat := by unfold maxU32Nat maxKernelChunkBytes at *; omega
  have hDmaRowGe : 2 * w ≤ alignUp (2 * w) 64 := c5_alignUp_64_ge (2 * w)
  have hDmaRow64 : alignUp (2 * w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * w)
  have hDmaRowU32 : alignUp (2 * w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * w) 64 ≤ h * alignUp (2 * w) 64 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" h (by omega)
  obtain ⟨wWout, hWoutE, hWoutD⟩ := c5_dim16_roundTrip "Wout" w (by omega)
  obtain ⟨wHout, hHoutE, hHoutD⟩ := c5_dim16_roundTrip "Hout" h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨⟨wConvCfg, hConvE, hKwD, hKhD, hSxD, hSyD, hPlD, hPtD, hHxD, hVyD⟩, _, _⟩ := neMatmul_static_regs_sound target
  obtain ⟨wNeCfg, hNeCfgE, hWKind, hWWidth, hSp, hDyn, hZP, hH17⟩ := c5_neCfg_fp16_dense target
  obtain ⟨wNeOp, hNeOpE, hOpBias, hOpUnsc, hOpPls, hOpRelu, hOpLut, hOpB20⟩ := c5_neOp_fp16_roundTrip biasInKernel act.isRelu
  obtain ⟨wNeScale, hNeScaleE, _, hNeScaleV, hNeScaleP⟩ := c5_neScale_one_ext
  obtain ⟨wNeCom, hNeComE, hNCKind, hNCShP, hNCShM, hNCShX, hNCF, hNCW⟩ :=
    encodeNeConvCommonWord_verifier_sound shPref shMax 0 0 hSh.1 hSh.2 (by omega) (by decide)
  obtain ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩ :=
    encodeNeConvTileWord_verifier_sound ocg 0 0 hOcg (by omega) (by omega)
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  have hKSAll : ∃ wKS, encodeKernelStageMulti 0 true false = .ok wKS ∧
      decodeFieldChecked kernelStageMultiLayout wKS "sparse" = .ok 0 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "kernEn" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "isLast" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "kernCfg" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "stage" = .ok 1 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wKS, hKSE, hKSSp, hKSEn, hKSL, hKSCfg, hKSSt⟩ := hKSAll
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wSlotOn, hSlotOnE, hSOEn, hSO20, hSOTask⟩ := c5_chunkSlot_on_roundTrip
  have hSlotOffE : ∃ w, encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotOff, hSlotOffE⟩ := hSlotOffE
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords 1 true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Group-0 blocks lemma for `f = 0, groups = 1`: exact definitional match to `vGroupBlocks false cout 0 ocg 0`!
  have hGrp0 := c5_vGroupBlocks0_props cout ocg (by omega)
  -- Conversions
  have hWinN : w.toUInt32.toNat = w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : h.toUInt32.toNat = h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : cin.toUInt32.toNat = cin := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCoutN : cout.toUInt32.toNat = cout := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hOcgN : ocg.toUInt32.toNat = ocg := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hChsN : chs.toUInt32.toNat = chs := c5_u32_toNat_eq _ hChsU32
  have hSrcRN : srcRow.toUInt32.toNat = srcRow := c5_u32_toNat_eq _ hSrcRowU32
  have hKernBN : kernelBaseOff.toUInt32.toNat = kernelBaseOff := c5_u32_toNat_eq _ hKernBaseU32
  have hChunkN : chunkSize.toUInt32.toNat = chunkSize := c5_u32_toNat_eq _ hChunkU32
  have hDmaRowN : (alignUp (2 * w) 64).toUInt32.toNat = alignUp (2 * w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (h * alignUp (2 * w) 64).toUInt32.toNat = h * alignUp (2 * w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hInExtEq : (cin - 1) * (h * alignUp (2 * w) 64) + h * alignUp (2 * w) 64 = cin * (h * alignUp (2 * w) 64) := by
    cases hc : cin with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hOutExtEq : (cout - 1) * (h * alignUp (2 * w) 64) + h * alignUp (2 * w) 64 = cout * (h * alignUp (2 * w) 64) := by
    cases hc : cout with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hInExtPos : cin * (h * alignUp (2 * w) 64) > 0 := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hOutExtPos : cout * (h * alignUp (2 * w) 64) > 0 := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNotInCap : ¬ (cin * (h * alignUp (2 * w) 64) > min inSurf.span.toNat inSurf.sect.size.toNat) := by omega
  have hNotOutCap : ¬ (cout * (h * alignUp (2 * w) 64) > min outSurf.span.toNat outSurf.sect.size.toNat) := by omega
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h1U : (1 : Nat).toUInt32 = 1 := rfl
  have hChsDef : chsBytesConv sh t = chs := by
    unfold chsBytesConv srcPxConv stripWidth; simp [sh, t, chs, stripW]
  have hSrcRowDef : srcRowStrideConv sh t = srcRow := by
    unfold srcRowStrideConv; simp [sh, t, hChsDef, srcRow]
  have hDchsDef : dchsBytesConv sh t = dchs := by
    unfold dchsBytesConv stripWidth; simp [sh, t, dchs, stripW, ConvSpec.outW]
  have hResRowDef : resRowStrideConv sh t = resRow := by
    unfold resRowStrideConv; simp [sh, t, hDchsDef, resRow]
  have hWideF : computeWide3x3Conv target sh t = false := rfl
  have hEffOcg : effOcgConv sh t = ocg := rfl
  have hShOutH : sh.outH = h := rfl
  have hShOutW : sh.outW = w := rfl
  have hShWin : sh.winReg = w := rfl
  have hShHin : sh.hinReg = h := rfl
  have hShPadL : sh.padLeft = 0 := rfl
  have hShPadT : sh.padTop = 0 := rfl
  have hShSparse : sh.isSparse = false := rfl
  have hShEff : sh.effMode = .dense := rfl
  have hCinChs : sh.cin * chs = srcRow := rfl
  have hCoutDchs : sh.cout * dchs = resRow := rfl
  have hNotCout1 : (cout == 1) = false := beq_false_of_ne (by omega)
  -- Split `direct` so write array lengths are completely concrete
  have hDirEq : direct = true := hDirEq0
  have hResCap : ¬ (resStageBase + ((1 : Nat) <<< ocg) * 512 > l2CapacityBytes) := by
    dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hOlapF : (srcStageBase < resStageBase + ((1 : Nat) <<< ocg) * 512 ∧
      resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩; dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hDirGe : min 32 w ≤ target.profile.directThreshold 0 shMax := of_decide_eq_true hDirEq
  let tdOut : TaskDesc := {
    taskId := 0, logNE := 0, eneOverride := some 1, isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := cin.toUInt32 },
        { byteAddr := regWout, value := wWout }, { byteAddr := regHout, value := wHout },
        { byteAddr := regCout, value := cout.toUInt32 },
        { byteAddr := regBatchN, value := 1 }, { byteAddr := regConvCfg, value := wConvCfg },
        { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
        { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regNeCfg, value := wNeCfg }, { byteAddr := regNeOp, value := wNeOp },
        { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS },
        { byteAddr := regSrc2Cfg, value := src2CfgValue },
        { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
        { byteAddr := regSrc1RowStride, value := srcRow.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := srcRow.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := srcRow.toUInt32 },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regResFmt, value := resFmtWordP1 },
        { byteAddr := regChunkSlot 0, value := wSlotOn },
        { byteAddr := regChunkOffset 0, value := 0 },
        { byteAddr := regChunkSize 0, value := chunkSize.toUInt32 },
        { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }],
    barWrites := #[
      { baseByteAddr := regKernelBaseLo, barSlot := kSlot, values := #[kernelBaseOff.toUInt32, 0] },
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
    kernelRelocs := #[{ barRecIndex := 0, payloadWordIndex := 0 }]
  }
  have hTdE : emitNeConvTask target 1 kSlot pt sync act cp = .ok tdOut := by
    have hRes := emitNeConvTask_conv1x1_eval target h w cin cout ocg shPref shMax th
      srcStageBase resStageBase kernelBaseOff chunkSize act biasInKernel direct kSlot inSlot outSlot
      wWin wHin wWout wHout wConvCfg wTH wNeCfg wNeOp wNeScale wNeCom wNeTile wSrc1Cfg wResCfg wKS
      wSrc1Dep wResDep wSlotOn wSlotOff wOut2 (by omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega) hSrcU32 hResU32 hChsU32 hSrcRowU32
      (fun h => by rw [hDirEq] at h; cases h) (fun h => by rw [hDirEq] at h; cases h) hKernBaseU32 hChunkU32 hDmaRowU32 hDmaU32
      hWinE hHinE hWoutE hHoutE hConvE hTHE hNeCfgE hNeOpE hNeScaleE hNeComE hNeTileE hSrc1CfgE hResCfgE
      hKSE hSrc1DepE hResDepE hSlotOnE hSlotOffE hOutWritesE
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, hDirEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]; rfl
  suffices hVer : ∃ l2 dr sy, verifyConvTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neConv, engine := .ne, isNeCompute := true,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl, rfl⟩
  have hGrp0NE := hGrp0.1
  have hGrp0Sum := hGrp0.2
  have hMinTh : min th h = th := Nat.min_eq_left hTh.2
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsConvD : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := cin.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWout, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHout, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := cout.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regConvCfg, value := wConvCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regConvCfg },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regNeCommon, value := wNeCom, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCommon },
      { byteAddr := regNeTile, value := wNeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regNeCfg, value := wNeCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCfg },
      { byteAddr := regNeOp, value := wNeOp, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeOp },
      { byteAddr := regNeScale, value := wNeScale, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeScale },
      { byteAddr := regKernelStage, value := wKS, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := chs.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) },
      { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) },
      { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) },
      { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 },
      { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 },
      { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 },
      { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 },
      { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 },
      { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 },
      { byteAddr := regKernelBaseLo, value := kernelBaseOff.toUInt32, barSlot := some kSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
      { byteAddr := regKernelBaseHi, value := 0, barSlot := some kSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
      { byteAddr := regSrc1BaseLo, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
      { byteAddr := regSrc1BaseHi, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
      { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
      { byteAddr := regResBaseLo, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
      { byteAddr := regResBaseHi, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
      { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }]
  let wsO : Array DecodedWrite := wsConvD
  have hWsDef : wsO = wsConvD := rfl
  clear_value wsO
  let tConv : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tConv := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tConv]; rw [hWsDef]
    rw [hHdrEq]; dsimp only [tdOut]; rw [c5_barFoldl_5_22121]
    simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl
  have hNoChunkInactive : ∀ s, 1 ≤ s → s < 16 →
      wsO.find? (fun w => w.byteAddr == regChunkSlot s) = none ∧
      wsO.find? (fun w => w.byteAddr == regChunkOffset s) = none ∧
      wsO.find? (fun w => w.byteAddr == regChunkSize s) = none := by
    have hAll : (List.range' 1 15).all (fun s =>
        (wsConvD.toList.map (·.byteAddr)).all (fun a => a != regChunkSlot s && a != regChunkOffset s && a != regChunkSize s)) = true := by
      simp only [wsConvD, List.map_cons, List.map_nil]; decide
    intro s h1 h2
    have hs := List.all_eq_true.mp hAll s (List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩)
    refine ⟨by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all),
            by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all),
            by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all)⟩
  rw [hTaskEq]; unfold verifyConvTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tConv false false _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords 1 rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
    (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) rfl
    ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hWsDef]; simp only [wsConvD, List.map_cons, List.map_nil]; decide)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok wsO _ (by rw [hWsDef]; simp only [wsConvD, List.map_cons, List.map_nil]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regConvCfg "convCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCommon "neCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeTile "neTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hWinD (c5_bind_ok hHinD (c5_bind_ok hWoutD (c5_bind_ok hHoutD (c5_bind_ok hTHD ?_))))
  refine c5_bind_ok hKwD (c5_bind_ok hKhD (c5_bind_ok hSxD (c5_bind_ok hSyD
    (c5_bind_ok hPlD (c5_bind_ok hPtD (c5_bind_ok hHxD (c5_bind_ok hVyD ?_)))))))
  refine c5_if_neg_ok (by change ¬ (targetCfgValue target != targetCfgValue target) = true; simp) ?_
  refine c5_bind_ok hNCKind (c5_bind_ok hNCShP (c5_bind_ok hNCShM (c5_bind_ok hNCShX (c5_bind_ok hNCF (c5_bind_ok hNCW ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_if_neg_ok (by simp [hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg (c5_bind_ok hNTFat (c5_bind_ok hNTWu ?_))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat < 8 || (128 : Nat) <<< 0 >>> shPref.toUInt32.toNat > 256) = true)
    simp only [hShPN]; dsimp only [stripW] at hStripB; simp; omega) ?_
  refine c5_if_neg_ok (by
    change ¬ (cin.toUInt32.toNat == 0 || cout.toUInt32.toNat == 0 || h.toUInt32.toNat == 0 || w.toUInt32.toNat == 0 || h.toUInt32.toNat == 0 || w.toUInt32.toNat == 0) = true
    simp [hCinN, hCoutN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg true _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hCinN, hInC]) ?_
  refine c5_if_neg_ok (by simp [hInH, hInW, hW]; omega) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hHinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hOutC, hHinN, hOutH, hWinN, hOutW]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCfg "neCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hWKind (c5_bind_ok hWWidth (c5_bind_ok hSp (c5_bind_ok hDyn (c5_bind_ok hZP (c5_bind_ok hH17 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_conv_h17_ok target ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hWinN, hHinN, hInW]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regDwGroups (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp [hOcgN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hOcgN]; exact hCout.2) ?_
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((srcRow.toUInt32.toNat < cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               (srcRow.toUInt32.toNat - cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true)
    rw [hSrcRN, hCinN, hWinN, hShPN]; simp [srcRow, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((srcRow.toUInt32.toNat != cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               srcRow.toUInt32.toNat != cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) = true)
    rw [hSrcRN, hCinN, hWinN, hShPN]; simp [srcRow, chs, stripW]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (true != decide (min 32 w.toUInt32.toNat ≤ target.profile.directThreshold 0 shMax.toUInt32.toNat))
    simp [hWinN, hShXN, hDirGe]) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hWsDef]; simp only [wsConvD, List.map_cons, List.map_nil]; decide)) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hHinN, hThN, hSrcRN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase < srcStageBase + min (th' + 1) (h' + 1) * srcRow
        rw [← hHS, ← hThS, hMinTh]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hHinN, hThN, hSrcRN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase + min (th' + 1) (h' + 1) * srcRow ≤ l2CapacityBytes
        rw [← hHS, ← hThS, hMinTh]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by change resStageBase.toUInt32.toNat < resStageBase.toUInt32.toNat + ((1 : Nat) <<< (0 + ocg.toUInt32.toNat + 0)) * 512
        simp only [hResBN, hOcgN, Nat.zero_add, Nat.add_zero]; exact Nat.lt_add_of_pos_right hDirResPos)
    (by change resStageBase.toUInt32.toNat + ((1 : Nat) <<< (0 + ocg.toUInt32.toNat + 0)) * 512 ≤ l2CapacityBytes
        simp only [hResBN, hOcgN, Nat.zero_add, Nat.add_zero]; exact Nat.not_lt.mp hResCap)
    (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hThN, hHinN, hSrcRN, hOcgN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase + min (th' + 1) (h' + 1) * srcRow ≤ resStageBase ∨
               resStageBase + ((1 : Nat) <<< (0 + ocg + 0)) * 512 ≤ srcStageBase
        rw [← hHS, ← hThS, hMinTh]; simp only [Nat.zero_add, Nat.add_zero]
        have hD := hL2Fit'.2.2; dsimp only [szRes, sz1] at hD; rw [hDirEq] at hD; simp only [↓reduceIte] at hD; exact hD)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_kern_ok wsO s!"task {tConv.taskIndex}"
    { byteAddr := regKernelStage, value := wKS, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage } (c5_find_list_some (by rw [hWsDef]; rfl)) hKSSp hKSEn hKSL hKSCfg hKSSt) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeOp "neOp" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hOpBias (c5_bind_ok hOpUnsc (c5_bind_ok hOpPls (c5_bind_ok hOpRelu (c5_bind_ok hOpLut (c5_bind_ok hOpB20 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hNotCout1]) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regScalarBias (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeScale "neScale" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hNeScaleV (c5_bind_ok hNeScaleP ?_)
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regKernelBaseLo regKernelBaseHi _ _ _ _ _ kSlot (.kernel kSec) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarK) ?_
  refine c5_if_neg_ok (by rw [hReloc]; decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  -- Chunk loop: `groups = 1, rep = 1`, `expectedSlotMap = (Array.replicate 16 none).set! 0 (some blocks)`
  refine c5_bind_ok (a := (Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))) (by
    have hZ : (0 : Nat).toUInt32.toNat = 0 := rfl
    have hRng1 : [:1 <<< 0].size = 1 := rfl
    have hRng1' : [:1].size = 1 := rfl
    have hRep1 : 1 <<< (1 - 1) >>> 0 = 1 := rfl
    cases target <;>
      (simp only [Target.profile, hCoutN, hOcgN, Std.Legacy.Range.forIn_eq_forIn_range', hZ, hRng1, hRng1', hRep1,
        Bool.false_eq_true, ↓reduceIte, List.range', List.forIn_cons, List.forIn_nil,
        Nat.add_zero, show ¬ (0 ≥ 16) by decide, bind, Except.bind, pure, Except.pure]
       split
       · rename_i hErr; split at hErr <;> cases hErr
       · rename_i hOk; split at hOk
         · cases hOk; rfl
         · rename_i hF; exact absurd hGrp0NE hF)) ?_
  let chunkAcc1 : Array VerifiedDramAccess × Nat :=
    (#[{ resource := BarResource.kernel,
         lo := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat,
         hi := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat,
         isWrite := false, port := DramAccessPort.kernel }], 0 + 1)
  refine c5_bind_ok (a := chunkAcc1) (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change forIn (m := Except String) (0 :: List.range' 1 15) _ _ = .ok chunkAcc1
    rw [List.forIn_cons]
    refine c5_bind_ok (a := ForInStep.yield
        (#[{ resource := BarResource.kernel,
             lo := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat,
             hi := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat,
             isWrite := false, port := DramAccessPort.kernel }], 0 + 1)) (by
      have hSlF : wsO.find? (fun w => w.byteAddr == regChunkSlot 0) =
          some { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      have hOffF : wsO.find? (fun w => w.byteAddr == regChunkOffset 0) =
          some { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      have hSzF : wsO.find? (fun w => w.byteAddr == regChunkSize 0) =
          some { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      dsimp +zetaHave only [tConv]
      split
      · rename_i h; exact absurd (h.symm.trans hSlF) (by simp)
      rename_i sw hSl
      have hSwEq : sw = { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) } :=
        Option.some.inj (hSl.symm.trans hSlF)
      subst hSwEq
      refine c5_bind_ok hSOEn (c5_bind_ok hSO20 (c5_bind_ok hSOTask ?_))
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      dsimp only [bind, Except.bind, pure, Except.pure]
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_pos_ok (by decide) ?_
      split
      rotate_left
      · rename_i _ h; exact False.elim (h _ hOffF)
      rename_i ow hOff
      have hOwEq : ow = { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) } :=
        Option.some.inj (hOff.symm.trans hOffF)
      subst hOwEq
      split
      rotate_left
      · rename_i _ h; exact False.elim (h _ hSzF)
      rename_i szw hSz
      have hSzwEq : szw = { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) } :=
        Option.some.inj (hSz.symm.trans hSzF)
      subst hSzwEq
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by
        change ¬ ((chunkSize.toUInt32.toNat == 0 || chunkSize.toUInt32.toNat % 64 != 0) = true)
        simp only [hChunkN, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or]; omega) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat > maxKernelChunkBytes)
        rw [hChunkN]; exact Nat.not_lt.mpr hChunk.2.2.1) ?_
      refine c5_if_neg_ok (by
        change ¬ (((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat > kSec.size.toNat)
        simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.add_zero, hKernBN, hChunkN]
        exact Nat.not_lt.mpr hChunk.2.2.2.2) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_pos_ok (by decide) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat < alignUp (0 + 2 * (c5_vGroupBlocks0 cout ocg).foldl (fun acc (_, n) => acc + n) 0 *
          (cin.toUInt32.toNat * 1 + (if (if biasInKernel then (1 : UInt32) else 0) == 1 then 1 else 0))) 64)
        simp only [hChunkN, hCinN, hGrp0Sum, Nat.zero_add, Nat.mul_one]
        have hB : (if (if biasInKernel then (1 : UInt32) else 0) == 1 then 1 else 0) = (if biasInKernel then 1 else 0) := by cases biasInKernel <;> rfl
        rw [hB]; exact Nat.not_lt.mpr hChunk.2.2.2.1) ?_
      rfl) ?_
    exact c5_conv_chunkLoop_inactive_ok wsO ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))) hNoChunkInactive
      (fun s h1 h2 => by
        have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
               s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun s st _ _ hs1 hs2 hs3 he => by
        dsimp +zetaHave only [tConv]
        split
        · rename_i h; dsimp only [bind, Except.bind, pure, Except.pure]
          have hSzN : (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome = false := by rw [hs3]; rfl
          have hOffN : (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = false := by rw [hs2]; rfl
          have hExpN : (if h : s < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size then
              ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[s] else none).isSome = false := by rw [he]; rfl
          refine c5_if_neg_ok (by decide) ?_
          refine c5_if_neg_ok (by change ¬ ((wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome && !false) = true; simp [hSzN]) ?_
          refine c5_if_neg_ok (by decide) ?_
          refine c5_if_neg_ok (by change ¬ (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = true; simp [hOffN]) ?_
          refine c5_if_neg_ok (by change ¬ (if h : s < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size then
              ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[s] else none).isSome = true; rw [he]; decide) ?_
          rfl
        · rename_i sw hSome; exact absurd (hSome.symm.trans hs1) (by simp)) _) ?_
  refine c5_if_neg_ok (by simp [chunkAcc1]) ?_
  -- Step 10: DMA deps, formats, bounds
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tConv.taskIndex}"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO cin.toUInt32.toNat h.toUInt32.toNat inSurf.width.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" s!"task {tConv.taskIndex}"
    { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride }
    { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride }
    (alignUp (2 * w) 64) (h * alignUp (2 * w) 64)
    (by rw [hCinN]; exact hCin.1) (by rw [hHinN]; exact hH.1) (by simp) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hInW]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hInExtEq]; exact hInExtPos) (by rw [hCinN, hHinN, hInExtEq]; exact hInCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResDep "resDep" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResFmt "resFmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO cout.toUInt32.toNat h.toUInt32.toNat w.toUInt32.toNat _ (min outSurf.span.toNat outSurf.sect.size.toNat) true
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" s!"task {tConv.taskIndex}"
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * w) 64) (h * alignUp (2 * w) 64)
    (by rw [hCoutN]; omega) (by rw [hHinN]; exact hH.1) (by simp) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCoutN, hHinN, hOutExtEq]; exact hOutExtPos) (by rw [hCoutN, hHinN, hOutExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  have hBatchN : wsO.find? (fun w => w.byteAddr == regBatchN) =
      some { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN } :=
    c5_find_list_some (by rw [hWsDef]; rfl)
  extract_lets -underBinder +onlyGivenNames jpBatch
  split
  case h_2 =>
    rename_i _ hNone
    exact False.elim (hNone _ hBatchN)
  rename_i wN hEq
  have hWEq : wN = { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN } :=
    Option.some.inj (hEq.symm.trans hBatchN)
  subst hWEq
  refine c5_if_neg_ok (by simp) ?_
  dsimp -zeta -zetaHave only [jpBatch]; clear jpBatch
  dsimp +zetaHave only [tConv]
  simp only [hCoutN, hNotCout1, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
    show (wKindFp16 == wKindFp16) = true from rfl,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.or_false, ↓reduceIte]
  let baseAllowedD : Array Nat :=
    #[regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regConvCfg, regTH, regNeCommon, regNeTile,
      regTargetCfg, regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regResCfg, regResBase,
      regNeCfg, regNeOp, regNeScale, regKernelStage, regKernelBaseLo, regKernelBaseHi].push regSrc2Cfg ++
    #[regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
      regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt] ++
    #[regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt] ++
    #[regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
  refine c5_bind_ok (a := baseAllowedD ++ #[regChunkSlot 0, regChunkOffset 0, regChunkSize 0]) (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change forIn (m := Except String) (0 :: List.range' 1 15) baseAllowedD _ = .ok (baseAllowedD ++ #[regChunkSlot 0, regChunkOffset 0, regChunkSize 0])
    rw [List.forIn_cons]
    simp only [show (0 : Nat) < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size by simp,
      show (((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[0]).isSome = true from rfl,
      ↓reduceIte, pure, Except.pure, bind, Except.bind]
    exact c5_conv_allowedLoop_inactive wsO _
      (fun s h1 h2 => (hNoChunkInactive s h1 h2).1)
      (fun s h1 h2 => by
        have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
               s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) _) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by
    rw [hWsDef]
    simp only [wsConvD, baseAllowedD, Array.toList_append, Array.toList_push,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    decide)) ?_
  rfl

set_option maxHeartbeats 800000 in
private theorem emitNeConvTask_verifyConvTaskMulti_staged
    (target : Target) (h w cin cout ocg shPref shMax th : Nat)
    (srcStageBase resStageBase kernelBaseOff chunkSize totalWords : Nat)
    (act : ConvActivation) (biasInKernel : Bool)
    (kSlot inSlot outSlot : UInt8)
    (kSec : SectionInfo) (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hH : 1 ≤ h ∧ h ≤ 65535) (hW : 1 ≤ w ∧ w ≤ 65535)
    (hCin : 1 ≤ cin ∧ cin ≤ 65535)
    (hOcg : ocg ≤ 4)
    (hCout : 2 ≤ cout ∧ cout ≤ target.profile.conv1x1MaxCout 0 ocg)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hTh : 1 ≤ th ∧ th ≤ h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarK : resolveBarTarget info kSlot = .ok (.kernel kSec))
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hReloc : info.relocPatchOffsets.contains (payloadOff regKernelBaseLo).toUInt32 = true)
    (hKernBaseU32 : kernelBaseOff ≤ maxU32Nat)
    (hChunk : chunkSize > 0 ∧ chunkSize % 64 = 0 ∧ chunkSize ≤ maxKernelChunkBytes ∧
      alignUp (2 * cout * (cin + (if biasInKernel then 1 else 0))) 64 ≤ chunkSize ∧
      kernelBaseOff + chunkSize ≤ kSec.size.toNat)
    (hInDir : inSurf.direction = .input) (hInN : inSurf.n = 1)
    (hInC : cin ≤ inSurf.channels.toNat) (hInH : h ≤ inSurf.height.toNat ∧ inSurf.height.toNat ≤ 65535)
    (hInW : inSurf.width.toNat = w)
    (hOutDir : outSurf.direction = .output) (hOutN : outSurf.n = 1)
    (hOutC : cout ≤ outSurf.channels.toNat) (hOutH : h ≤ outSurf.height.toNat)
    (hOutW : outSurf.width.toNat = w)
    (hInCap : cin * (h * alignUp (2 * w) 64) ≤ min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutCap : cout * (h * alignUp (2 * w) 64) ≤ min outSurf.span.toNat outSurf.sect.size.toNat)
    (hDmaU32 : h * alignUp (2 * w) 64 ≤ maxU32Nat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp w 8) (max stripW 32)
      let srcRow := cin * chs
      let sz1 := th * srcRow
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 w
      let dchs := 2 * min (alignUp w 8) (max stripW 32)
      let resRow := cout * dchs
      let szRes := if direct then ((1 : Nat) <<< ocg) * 512 else th * resRow
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold 0 shMax ≥ min 32 w) = false) :
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 w)
    let sh : ConvSpec := {
      kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same
    }
    let t : Tiling := {
      logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let cp : ConvTaskPlan := {
      shape := sh, tiling := t, direct := direct,
      srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let packed : PackedKernel := {
      bytes := ByteArray.empty, slots := #[{ slot := 0, offset := 0, size := chunkSize }],
      biasInKernel := biasInKernel, scalarBiasBits := 0, lutPayload := none
    }
    let shIn4 : Shape4D := { n := 1, c := cin, h := h, w := w }
    let shOut4 : Shape4D := { n := 1, c := cout, h := h, w := w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "conv1x1", logicalId := "conv1x1", opKind := "neConv",
        engine := .ne, isNeCompute := true,
        op := .neConv 1 1 1 1 .same .dense cin cout (.fp16 ByteArray.empty) none act none 0 "conv",
        tilePlan := .neConv cp none biasInKernel, inputs := #[0], output := 1, outShape := shOut4
      },
      src1Storage := .surface 0 .input inSlot 0 {} shIn4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} shOut4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      packedKernel? := some packed, packedQuantKernel? := none, kernelBaseOff := kernelBaseOff
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeConvTask target 1 kSlot pt sync act cp = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 1 true true 0 none none = .ok hdr ∧
      verifyConvTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neConv ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  intro direct sh t cp packed shIn4 shOut4 pt sync
  let stripW := (128 : Nat) >>> shPref
  let chs := 2 * min (alignUp w 8) (max stripW 32)
  let srcRow := cin * chs
  let sz1 := th * srcRow
  let dchs := 2 * min (alignUp w 8) (max stripW 32)
  let resRow := cout * dchs
  let szRes := if direct then ((1 : Nat) <<< ocg) * 512 else th * resRow
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds 0 shPref (by omega) (by omega)
  have hCoutU16 : cout ≤ 65535 := by
    have hmax := hCout.2; cases target <;> simp [Target.profile, TargetProfile.conv1x1MaxCout] at hmax
    · have : ocg = 0 ∨ ocg = 1 ∨ ocg = 2 ∨ ocg = 3 ∨ ocg = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    · have : ocg = 0 ∨ ocg = 1 ∨ ocg = 2 ∨ ocg = 3 ∨ ocg = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have hChsPos : chs > 0 := by dsimp only [chs]; have := c5_alignUp_8_ge w; omega
  have hDchsPos : dchs > 0 := by dsimp only [dchs]; have := c5_alignUp_8_ge w; omega
  have hSrcRowPos : srcRow > 0 := Nat.mul_pos (by omega) hChsPos
  have hResRowPos : resRow > 0 := Nat.mul_pos (by omega) hDchsPos
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hSrcRowPos
  have hDirResPos : ((1 : Nat) <<< ocg) * 512 > 0 := by
    have hpow : 0 < (1 : Nat) <<< ocg := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, chs, srcRow, sz1, dchs, resRow, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hSrcRowLe : srcRow ≤ sz1 := Nat.le_mul_of_pos_left srcRow (by omega)
  have hSrcRowU32 : srcRow ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hChsLe : chs ≤ srcRow := Nat.le_mul_of_pos_left chs (by omega)
  have hChsU32 : chs ≤ maxU32Nat := by omega
  have hChunkU32 : chunkSize ≤ maxU32Nat := by unfold maxU32Nat maxKernelChunkBytes at *; omega
  have hDmaRowGe : 2 * w ≤ alignUp (2 * w) 64 := c5_alignUp_64_ge (2 * w)
  have hDmaRow64 : alignUp (2 * w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * w)
  have hDmaRowU32 : alignUp (2 * w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * w) 64 ≤ h * alignUp (2 * w) 64 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" h (by omega)
  obtain ⟨wWout, hWoutE, hWoutD⟩ := c5_dim16_roundTrip "Wout" w (by omega)
  obtain ⟨wHout, hHoutE, hHoutD⟩ := c5_dim16_roundTrip "Hout" h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨⟨wConvCfg, hConvE, hKwD, hKhD, hSxD, hSyD, hPlD, hPtD, hHxD, hVyD⟩, _, _⟩ := neMatmul_static_regs_sound target
  obtain ⟨wNeCfg, hNeCfgE, hWKind, hWWidth, hSp, hDyn, hZP, hH17⟩ := c5_neCfg_fp16_dense target
  obtain ⟨wNeOp, hNeOpE, hOpBias, hOpUnsc, hOpPls, hOpRelu, hOpLut, hOpB20⟩ := c5_neOp_fp16_roundTrip biasInKernel act.isRelu
  obtain ⟨wNeScale, hNeScaleE, _, hNeScaleV, hNeScaleP⟩ := c5_neScale_one_ext
  obtain ⟨wNeCom, hNeComE, hNCKind, hNCShP, hNCShM, hNCShX, hNCF, hNCW⟩ :=
    encodeNeConvCommonWord_verifier_sound shPref shMax 0 0 hSh.1 hSh.2 (by omega) (by decide)
  obtain ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩ :=
    encodeNeConvTileWord_verifier_sound ocg 0 0 hOcg (by omega) (by omega)
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  have hKSAll : ∃ wKS, encodeKernelStageMulti 0 true false = .ok wKS ∧
      decodeFieldChecked kernelStageMultiLayout wKS "sparse" = .ok 0 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "kernEn" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "isLast" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "kernCfg" = .ok 1 ∧
      decodeFieldChecked kernelStageMultiLayout wKS "stage" = .ok 1 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wKS, hKSE, hKSSp, hKSEn, hKSL, hKSCfg, hKSSt⟩ := hKSAll
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wSlotOn, hSlotOnE, hSOEn, hSO20, hSOTask⟩ := c5_chunkSlot_on_roundTrip
  have hSlotOffE : ∃ w, encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", 0)] = .ok w := ⟨_, rfl⟩
  obtain ⟨wSlotOff, hSlotOffE⟩ := hSlotOffE
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords 1 true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Group-0 blocks lemma for `f = 0, groups = 1`: exact definitional match to `vGroupBlocks false cout 0 ocg 0`!
  have hGrp0 := c5_vGroupBlocks0_props cout ocg (by omega)
  -- Conversions
  have hWinN : w.toUInt32.toNat = w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : h.toUInt32.toNat = h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : cin.toUInt32.toNat = cin := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCoutN : cout.toUInt32.toNat = cout := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hOcgN : ocg.toUInt32.toNat = ocg := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hChsN : chs.toUInt32.toNat = chs := c5_u32_toNat_eq _ hChsU32
  have hSrcRN : srcRow.toUInt32.toNat = srcRow := c5_u32_toNat_eq _ hSrcRowU32
  have hKernBN : kernelBaseOff.toUInt32.toNat = kernelBaseOff := c5_u32_toNat_eq _ hKernBaseU32
  have hChunkN : chunkSize.toUInt32.toNat = chunkSize := c5_u32_toNat_eq _ hChunkU32
  have hDmaRowN : (alignUp (2 * w) 64).toUInt32.toNat = alignUp (2 * w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (h * alignUp (2 * w) 64).toUInt32.toNat = h * alignUp (2 * w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hInExtEq : (cin - 1) * (h * alignUp (2 * w) 64) + h * alignUp (2 * w) 64 = cin * (h * alignUp (2 * w) 64) := by
    cases hc : cin with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hOutExtEq : (cout - 1) * (h * alignUp (2 * w) 64) + h * alignUp (2 * w) 64 = cout * (h * alignUp (2 * w) 64) := by
    cases hc : cout with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hInExtPos : cin * (h * alignUp (2 * w) 64) > 0 := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hOutExtPos : cout * (h * alignUp (2 * w) 64) > 0 := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNotInCap : ¬ (cin * (h * alignUp (2 * w) 64) > min inSurf.span.toNat inSurf.sect.size.toNat) := by omega
  have hNotOutCap : ¬ (cout * (h * alignUp (2 * w) 64) > min outSurf.span.toNat outSurf.sect.size.toNat) := by omega
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h1U : (1 : Nat).toUInt32 = 1 := rfl
  have hChsDef : chsBytesConv sh t = chs := by
    unfold chsBytesConv srcPxConv stripWidth; simp [sh, t, chs, stripW]
  have hSrcRowDef : srcRowStrideConv sh t = srcRow := by
    unfold srcRowStrideConv; simp [sh, t, hChsDef, srcRow]
  have hDchsDef : dchsBytesConv sh t = dchs := by
    unfold dchsBytesConv stripWidth; simp [sh, t, dchs, stripW, ConvSpec.outW]
  have hResRowDef : resRowStrideConv sh t = resRow := by
    unfold resRowStrideConv; simp [sh, t, hDchsDef, resRow]
  have hWideF : computeWide3x3Conv target sh t = false := rfl
  have hEffOcg : effOcgConv sh t = ocg := rfl
  have hShOutH : sh.outH = h := rfl
  have hShOutW : sh.outW = w := rfl
  have hShWin : sh.winReg = w := rfl
  have hShHin : sh.hinReg = h := rfl
  have hShPadL : sh.padLeft = 0 := rfl
  have hShPadT : sh.padTop = 0 := rfl
  have hShSparse : sh.isSparse = false := rfl
  have hShEff : sh.effMode = .dense := rfl
  have hCinChs : sh.cin * chs = srcRow := rfl
  have hCoutDchs : sh.cout * dchs = resRow := rfl
  have hNotCout1 : (cout == 1) = false := beq_false_of_ne (by omega)
  -- Split `direct` so write array lengths are completely concrete
  have hDirEq : direct = false := hDirEq0
  have hResFitF : resStageBase + th * resRow ≤ l2CapacityBytes := by
    dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [Bool.false_eq_true, ↓reduceIte] at hL2Fit'; exact hL2Fit'.2.1
  have hResRowLe : resRow ≤ th * resRow := Nat.le_mul_of_pos_left resRow (by omega)
  have hResRowU32 : resRow ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hDchsLe : dchs ≤ resRow := Nat.le_mul_of_pos_left dchs (by omega)
  have hDchsU32 : dchs ≤ maxU32Nat := by omega
  have hDchsN : dchs.toUInt32.toNat = dchs := c5_u32_toNat_eq _ hDchsU32
  have hResRN : resRow.toUInt32.toNat = resRow := c5_u32_toNat_eq _ hResRowU32
  have hResCap : ¬ (resStageBase + th * resRow > l2CapacityBytes) := by omega
  have hOlapF : (srcStageBase < resStageBase + th * resRow ∧ resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩; dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [Bool.false_eq_true, ↓reduceIte] at hL2Fit'; omega
  have hDirLt : ¬ (min 32 w ≤ target.profile.directThreshold 0 shMax) := of_decide_eq_false hDirEq
  let tdOut : TaskDesc := {
    taskId := 0, logNE := 0, eneOverride := some 1, isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := cin.toUInt32 },
        { byteAddr := regWout, value := wWout }, { byteAddr := regHout, value := wHout },
        { byteAddr := regCout, value := cout.toUInt32 },
        { byteAddr := regBatchN, value := 1 }, { byteAddr := regConvCfg, value := wConvCfg },
        { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
        { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regNeCfg, value := wNeCfg }, { byteAddr := regNeOp, value := wNeOp },
        { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS },
        { byteAddr := regSrc2Cfg, value := src2CfgValue },
        { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
        { byteAddr := regSrc1RowStride, value := srcRow.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := srcRow.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := srcRow.toUInt32 },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32 },
        { byteAddr := regResFmt, value := resFmtWordP1 },
        { byteAddr := regResChanStride, value := dchs.toUInt32 },
        { byteAddr := regResRowStride, value := resRow.toUInt32 },
        { byteAddr := regResRowBytesA, value := resRow.toUInt32 },
        { byteAddr := regResRowBytesB, value := resRow.toUInt32 },
        { byteAddr := regChunkSlot 0, value := wSlotOn },
        { byteAddr := regChunkOffset 0, value := 0 },
        { byteAddr := regChunkSize 0, value := chunkSize.toUInt32 },
        { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }],
    barWrites := #[
      { baseByteAddr := regKernelBaseLo, barSlot := kSlot, values := #[kernelBaseOff.toUInt32, 0] },
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
    kernelRelocs := #[{ barRecIndex := 0, payloadWordIndex := 0 }]
  }
  have hTdE : emitNeConvTask target 1 kSlot pt sync act cp = .ok tdOut := by
    have hRes := emitNeConvTask_conv1x1_eval target h w cin cout ocg shPref shMax th
      srcStageBase resStageBase kernelBaseOff chunkSize act biasInKernel direct kSlot inSlot outSlot
      wWin wHin wWout wHout wConvCfg wTH wNeCfg wNeOp wNeScale wNeCom wNeTile wSrc1Cfg wResCfg wKS
      wSrc1Dep wResDep wSlotOn wSlotOff wOut2 (by omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega) hSrcU32 hResU32 hChsU32 hSrcRowU32
      (fun _ => hDchsU32) (fun _ => hResRowU32) hKernBaseU32 hChunkU32 hDmaRowU32 hDmaU32
      hWinE hHinE hWoutE hHoutE hConvE hTHE hNeCfgE hNeOpE hNeScaleE hNeComE hNeTileE hSrc1CfgE hResCfgE
      hKSE hSrc1DepE hResDepE hSlotOnE hSlotOffE hOutWritesE
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, hDirEq, Bool.not_false, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]; rfl
  suffices hVer : ∃ l2 dr sy, verifyConvTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neConv, engine := .ne, isNeCompute := true,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl, rfl⟩
  have hGrp0NE := hGrp0.1
  have hGrp0Sum := hGrp0.2
  have hMinTh : min th h = th := Nat.min_eq_left hTh.2
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsConvS : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := cin.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWout, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHout, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := cout.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regConvCfg, value := wConvCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regConvCfg },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regNeCommon, value := wNeCom, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCommon },
      { byteAddr := regNeTile, value := wNeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regNeCfg, value := wNeCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCfg },
      { byteAddr := regNeOp, value := wNeOp, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeOp },
      { byteAddr := regNeScale, value := wNeScale, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeScale },
      { byteAddr := regKernelStage, value := wKS, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := chs.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := srcRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regResChanStride, value := dchs.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResChanStride },
      { byteAddr := regResRowStride, value := resRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowStride },
      { byteAddr := regResRowBytesA, value := resRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesA },
      { byteAddr := regResRowBytesB, value := resRow.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesB },
      { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) },
      { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) },
      { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) },
      { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 },
      { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 },
      { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 },
      { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 },
      { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 },
      { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 },
      { byteAddr := regKernelBaseLo, value := kernelBaseOff.toUInt32, barSlot := some kSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseLo },
      { byteAddr := regKernelBaseHi, value := 0, barSlot := some kSlot, recordLen := 2, payloadOffset := payloadOff regKernelBaseHi },
      { byteAddr := regSrc1BaseLo, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
      { byteAddr := regSrc1BaseHi, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
      { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
      { byteAddr := regResBaseLo, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
      { byteAddr := regResBaseHi, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
      { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }]
  let wsO : Array DecodedWrite := wsConvS
  have hWsDef : wsO = wsConvS := rfl
  clear_value wsO
  let tConv : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tConv := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tConv]; rw [hWsDef]
    rw [hHdrEq]; dsimp only [tdOut]; rw [c5_barFoldl_5_22121]
    simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl
  have hNoChunkInactive : ∀ s, 1 ≤ s → s < 16 →
      wsO.find? (fun w => w.byteAddr == regChunkSlot s) = none ∧
      wsO.find? (fun w => w.byteAddr == regChunkOffset s) = none ∧
      wsO.find? (fun w => w.byteAddr == regChunkSize s) = none := by
    have hAll : (List.range' 1 15).all (fun s =>
        (wsConvS.toList.map (·.byteAddr)).all (fun a => a != regChunkSlot s && a != regChunkOffset s && a != regChunkSize s)) = true := by
      simp only [wsConvS, List.map_cons, List.map_nil]; decide
    intro s h1 h2
    have hs := List.all_eq_true.mp hAll s (List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩)
    refine ⟨by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all),
            by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all),
            by rw [hWsDef]; exact c5_findDecodedWrite_none_of_not_mem _ _ (List.all_eq_true.mpr fun a ha => by have := List.all_eq_true.mp hs a ha; simp_all)⟩
  rw [hTaskEq]; unfold verifyConvTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tConv false false _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords 1 rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
    (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) rfl
    ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hWsDef]; simp only [wsConvS, List.map_cons, List.map_nil]; decide)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok wsO _ (by rw [hWsDef]; simp only [wsConvS, List.map_cons, List.map_nil]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regConvCfg "convCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCommon "neCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeTile "neTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hWinD (c5_bind_ok hHinD (c5_bind_ok hWoutD (c5_bind_ok hHoutD (c5_bind_ok hTHD ?_))))
  refine c5_bind_ok hKwD (c5_bind_ok hKhD (c5_bind_ok hSxD (c5_bind_ok hSyD
    (c5_bind_ok hPlD (c5_bind_ok hPtD (c5_bind_ok hHxD (c5_bind_ok hVyD ?_)))))))
  refine c5_if_neg_ok (by change ¬ (targetCfgValue target != targetCfgValue target) = true; simp) ?_
  refine c5_bind_ok hNCKind (c5_bind_ok hNCShP (c5_bind_ok hNCShM (c5_bind_ok hNCShX (c5_bind_ok hNCF (c5_bind_ok hNCW ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_if_neg_ok (by simp [hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg (c5_bind_ok hNTFat (c5_bind_ok hNTWu ?_))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat < 8 || (128 : Nat) <<< 0 >>> shPref.toUInt32.toNat > 256) = true)
    simp only [hShPN]; dsimp only [stripW] at hStripB; simp; omega) ?_
  refine c5_if_neg_ok (by
    change ¬ (cin.toUInt32.toNat == 0 || cout.toUInt32.toNat == 0 || h.toUInt32.toNat == 0 || w.toUInt32.toNat == 0 || h.toUInt32.toNat == 0 || w.toUInt32.toNat == 0) = true
    simp [hCinN, hCoutN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg false _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hCinN, hInC]) ?_
  refine c5_if_neg_ok (by simp [hInH, hInW, hW]; omega) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hHinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hOutC, hHinN, hOutH, hWinN, hOutW]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCfg "neCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hWKind (c5_bind_ok hWWidth (c5_bind_ok hSp (c5_bind_ok hDyn (c5_bind_ok hZP (c5_bind_ok hH17 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_conv_h17_ok target ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hWinN, hHinN, hInW]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regDwGroups (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp [hOcgN]; omega) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hOcgN]; exact hCout.2) ?_
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))
    rw [hChsN, hWinN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((srcRow.toUInt32.toNat < cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               (srcRow.toUInt32.toNat - cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true)
    rw [hSrcRN, hCinN, hWinN, hShPN]; simp [srcRow, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((srcRow.toUInt32.toNat != cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               srcRow.toUInt32.toNat != cin.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) = true)
    rw [hSrcRN, hCinN, hWinN, hShPN]; simp [srcRow, chs, stripW]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (false != decide (min 32 w.toUInt32.toNat ≤ target.profile.directThreshold 0 shMax.toUInt32.toNat))
    simp [hWinN, hShXN, hDirLt]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResChanStride "resChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowStride "resRowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesA "resRowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesB "resRowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (dchs.toUInt32.toNat != 2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))
    rw [hDchsN, hWinN, hShPN]; simp [dchs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((resRow.toUInt32.toNat < cout.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               (resRow.toUInt32.toNat - cout.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true)
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [resRow, dchs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((resRow.toUInt32.toNat != cout.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32)) ||
               resRow.toUInt32.toNat != cout.toUInt32.toNat * (2 * min (alignUp w.toUInt32.toNat 8) (max ((128 : Nat) <<< 0 >>> shPref.toUInt32.toNat) 32))) = true)
    rw [hResRN, hCoutN, hWinN, hShPN]; simp [resRow, dchs, stripW]) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hHinN, hThN, hSrcRN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase < srcStageBase + min (th' + 1) (h' + 1) * srcRow
        rw [← hHS, ← hThS, hMinTh]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hHinN, hThN, hSrcRN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase + min (th' + 1) (h' + 1) * srcRow ≤ l2CapacityBytes
        rw [← hHS, ← hThS, hMinTh]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hThN, hResRN]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hResRowPos))
    (by simp only [hResBN, hThN, hResRN]; exact Nat.not_lt.mp hResCap) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hThN, hHinN, hSrcRN, hResRN]
        cases hHS : h with | zero => omega | succ h' =>
        cases hThS : th with | zero => omega | succ th' =>
        change srcStageBase + min (th' + 1) (h' + 1) * srcRow ≤ resStageBase ∨
               resStageBase + (th' + 1) * resRow ≤ srcStageBase
        rw [← hHS, ← hThS, hMinTh]
        have hD := hL2Fit'.2.2; dsimp only [szRes, sz1] at hD; rw [hDirEq] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD; exact hD)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_kern_ok wsO s!"task {tConv.taskIndex}"
    { byteAddr := regKernelStage, value := wKS, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage } (c5_find_list_some (by rw [hWsDef]; rfl)) hKSSp hKSEn hKSL hKSCfg hKSSt) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeOp "neOp" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hOpBias (c5_bind_ok hOpUnsc (c5_bind_ok hOpPls (c5_bind_ok hOpRelu (c5_bind_ok hOpLut (c5_bind_ok hOpB20 ?_)))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hCoutN, hNotCout1]) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regScalarBias (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeScale "neScale" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hNeScaleV (c5_bind_ok hNeScaleP ?_)
  refine c5_if_pos_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regKernelBaseLo regKernelBaseHi _ _ _ _ _ kSlot (.kernel kSec) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarK) ?_
  refine c5_if_neg_ok (by rw [hReloc]; decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (a := (Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))) (by
    have hZ : (0 : Nat).toUInt32.toNat = 0 := rfl
    have hRng1 : [:1 <<< 0].size = 1 := rfl
    have hRng1' : [:1].size = 1 := rfl
    have hRep1 : 1 <<< (1 - 1) >>> 0 = 1 := rfl
    cases target <;>
      (simp only [Target.profile, hCoutN, hOcgN, Std.Legacy.Range.forIn_eq_forIn_range', hZ, hRng1, hRng1', hRep1,
        Bool.false_eq_true, ↓reduceIte, List.range', List.forIn_cons, List.forIn_nil,
        Nat.add_zero, show ¬ (0 ≥ 16) by decide, bind, Except.bind, pure, Except.pure]
       split
       · rename_i hErr; split at hErr <;> cases hErr
       · rename_i hOk; split at hOk
         · cases hOk; rfl
         · rename_i hF; exact absurd hGrp0NE hF)) ?_
  let chunkAcc1 : Array VerifiedDramAccess × Nat :=
    (#[{ resource := BarResource.kernel,
         lo := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat,
         hi := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat,
         isWrite := false, port := DramAccessPort.kernel }], 0 + 1)
  refine c5_bind_ok (a := chunkAcc1) (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change forIn (m := Except String) (0 :: List.range' 1 15) _ _ = .ok chunkAcc1
    rw [List.forIn_cons]
    refine c5_bind_ok (a := ForInStep.yield
        (#[{ resource := BarResource.kernel,
             lo := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat,
             hi := ((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat,
             isWrite := false, port := DramAccessPort.kernel }], 0 + 1)) (by
      have hSlF : wsO.find? (fun w => w.byteAddr == regChunkSlot 0) =
          some { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      have hOffF : wsO.find? (fun w => w.byteAddr == regChunkOffset 0) =
          some { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      have hSzF : wsO.find? (fun w => w.byteAddr == regChunkSize 0) =
          some { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) } :=
        c5_find_list_some (by rw [hWsDef]; rfl)
      dsimp +zetaHave only [tConv]
      split
      · rename_i h; exact absurd (h.symm.trans hSlF) (by simp)
      rename_i sw hSl
      have hSwEq : sw = { byteAddr := regChunkSlot 0, value := wSlotOn, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSlot 0) } :=
        Option.some.inj (hSl.symm.trans hSlF)
      subst hSwEq
      refine c5_bind_ok hSOEn (c5_bind_ok hSO20 (c5_bind_ok hSOTask ?_))
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_neg_ok (by decide) ?_
      dsimp only [bind, Except.bind, pure, Except.pure]
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_pos_ok (by decide) ?_
      split
      rotate_left
      · rename_i _ h; exact False.elim (h _ hOffF)
      rename_i ow hOff
      have hOwEq : ow = { byteAddr := regChunkOffset 0, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset 0) } :=
        Option.some.inj (hOff.symm.trans hOffF)
      subst hOwEq
      split
      rotate_left
      · rename_i _ h; exact False.elim (h _ hSzF)
      rename_i szw hSz
      have hSzwEq : szw = { byteAddr := regChunkSize 0, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize 0) } :=
        Option.some.inj (hSz.symm.trans hSzF)
      subst hSzwEq
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by
        change ¬ ((chunkSize.toUInt32.toNat == 0 || chunkSize.toUInt32.toNat % 64 != 0) = true)
        simp only [hChunkN, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or]; omega) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat > maxKernelChunkBytes)
        rw [hChunkN]; exact Nat.not_lt.mpr hChunk.2.2.1) ?_
      refine c5_if_neg_ok (by
        change ¬ (((0 : UInt32).toNat <<< 32 ||| kernelBaseOff.toUInt32.toNat) + (0 : UInt32).toNat + chunkSize.toUInt32.toNat > kSec.size.toNat)
        simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.add_zero, hKernBN, hChunkN]
        exact Nat.not_lt.mpr hChunk.2.2.2.2) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by simp) ?_
      refine c5_if_neg_ok (by decide) ?_
      refine c5_if_pos_ok (by decide) ?_
      refine c5_if_neg_ok (by
        change ¬ (chunkSize.toUInt32.toNat < alignUp (0 + 2 * (c5_vGroupBlocks0 cout ocg).foldl (fun acc (_, n) => acc + n) 0 *
          (cin.toUInt32.toNat * 1 + (if (if biasInKernel then (1 : UInt32) else 0) == 1 then 1 else 0))) 64)
        simp only [hChunkN, hCinN, hGrp0Sum, Nat.zero_add, Nat.mul_one]
        have hB : (if (if biasInKernel then (1 : UInt32) else 0) == 1 then 1 else 0) = (if biasInKernel then 1 else 0) := by cases biasInKernel <;> rfl
        rw [hB]; exact Nat.not_lt.mpr hChunk.2.2.2.1) ?_
      rfl) ?_
    exact c5_conv_chunkLoop_inactive_ok wsO ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))) hNoChunkInactive
      (fun s h1 h2 => by
        have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
               s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun s st _ _ hs1 hs2 hs3 he => by
        dsimp +zetaHave only [tConv]
        split
        · rename_i h; dsimp only [bind, Except.bind, pure, Except.pure]
          have hSzN : (wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome = false := by rw [hs3]; rfl
          have hOffN : (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = false := by rw [hs2]; rfl
          have hExpN : (if h : s < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size then
              ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[s] else none).isSome = false := by rw [he]; rfl
          refine c5_if_neg_ok (by decide) ?_
          refine c5_if_neg_ok (by change ¬ ((wsO.find? (fun w => w.byteAddr == regChunkSize s)).isSome && !false) = true; simp [hSzN]) ?_
          refine c5_if_neg_ok (by decide) ?_
          refine c5_if_neg_ok (by change ¬ (wsO.find? (fun w => w.byteAddr == regChunkOffset s)).isSome = true; simp [hOffN]) ?_
          refine c5_if_neg_ok (by change ¬ (if h : s < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size then
              ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[s] else none).isSome = true; rw [he]; decide) ?_
          rfl
        · rename_i sw hSome; exact absurd (hSome.symm.trans hs1) (by simp)) _) ?_
  refine c5_if_neg_ok (by simp [chunkAcc1]) ?_
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tConv.taskIndex}"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO cin.toUInt32.toNat h.toUInt32.toNat inSurf.width.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" s!"task {tConv.taskIndex}"
    { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride }
    { byteAddr := regSrc1DmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride }
    (alignUp (2 * w) 64) (h * alignUp (2 * w) 64)
    (by rw [hCinN]; exact hCin.1) (by rw [hHinN]; exact hH.1) (by simp) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hInW]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hInExtEq]; exact hInExtPos) (by rw [hCinN, hHinN, hInExtEq]; exact hInCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResDep "resDep" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResFmt "resFmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO cout.toUInt32.toNat h.toUInt32.toNat w.toUInt32.toNat _ (min outSurf.span.toNat outSurf.sect.size.toNat) true
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" s!"task {tConv.taskIndex}"
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (h * alignUp (2 * w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * w) 64) (h * alignUp (2 * w) 64)
    (by rw [hCoutN]; omega) (by rw [hHinN]; exact hH.1) (by simp) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCoutN, hHinN, hOutExtEq]; exact hOutExtPos) (by rw [hCoutN, hHinN, hOutExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  have hBatchN : wsO.find? (fun w => w.byteAddr == regBatchN) =
      some { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN } :=
    c5_find_list_some (by rw [hWsDef]; rfl)
  extract_lets -underBinder +onlyGivenNames jpBatch
  split
  case h_2 =>
    rename_i _ hNone
    exact False.elim (hNone _ hBatchN)
  rename_i wN hEq
  have hWEq : wN = { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN } :=
    Option.some.inj (hEq.symm.trans hBatchN)
  subst hWEq
  refine c5_if_neg_ok (by simp) ?_
  dsimp -zeta -zetaHave only [jpBatch]; clear jpBatch
  dsimp +zetaHave only [tConv]
  simp only [hCoutN, hNotCout1, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
    show (wKindFp16 == wKindFp16) = true from rfl,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.or_false, ↓reduceIte]
  let baseAllowedS : Array Nat :=
    #[regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regConvCfg, regTH, regNeCommon, regNeTile,
      regTargetCfg, regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regResCfg, regResBase,
      regNeCfg, regNeOp, regNeScale, regKernelStage, regKernelBaseLo, regKernelBaseHi].push regSrc2Cfg ++
    #[regSrc1RowBytesA, regSrc1RowBytesB, regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
      regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt] ++
    #[regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt] ++
    #[regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB] ++
    #[regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]
  refine c5_bind_ok (a := baseAllowedS ++ #[regChunkSlot 0, regChunkOffset 0, regChunkSize 0]) (by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change forIn (m := Except String) (0 :: List.range' 1 15) baseAllowedS _ = .ok (baseAllowedS ++ #[regChunkSlot 0, regChunkOffset 0, regChunkSize 0])
    rw [List.forIn_cons]
    simp only [show (0 : Nat) < ((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg))).size by simp,
      show (((Array.replicate 16 none).set! 0 (some (c5_vGroupBlocks0 cout ocg)))[0]).isSome = true from rfl,
      ↓reduceIte, pure, Except.pure, bind, Except.bind]
    exact c5_conv_allowedLoop_inactive wsO _
      (fun s h1 h2 => (hNoChunkInactive s h1 h2).1)
      (fun s h1 h2 => by
        have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
               s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) _) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by
    rw [hWsDef]
    simp only [wsConvS, baseAllowedS, Array.toList_append, Array.toList_push,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    decide)) ?_
  rfl



/-- **Deliverable 3.3 (Real `emitNeConvTask` → Real TCB `verifyConvTaskMulti`)**:
    For a single NE/PE task that is both first and last (`totalTasks = 1`, task id 0, default
    `TaskSyncInfo`), reading its input from a BAR-bound input surface and writing its result to a
    BAR-bound output surface (no L2-resident or BAR 3 scratch operands), and for ANY `target : Target`, symbolic 1×1 dense fp16 convolution `(h, w, cin, cout)` with
    `2 ≤ cout ≤ target.profile.conv1x1MaxCout 0 ocg`, `ocg ≤ 4`, `shPref ≤ shMax ≤ 4`, `1 ≤ th ≤ h`,
    ANY activation `act` (no LUT payload), `biasInKernel : Bool`, valid 64B-aligned `__KERN_0` chunk at `kernelBaseOff`
    with matching Mach-O relocation in `info.relocPatchOffsets`, disjoint 64B-aligned L2 staging bases
    within 2 MiB, and BAR-bound input/output/kernel sections in `info`,
    `emitNeConvTask` emits a `TaskDesc` whose decoded task passes the REAL TCB verifier
    `Vane.Verify.verifyConvTaskMulti` with `.ok fp`, `fp.kind = .neConv`, `fp.engine = .ne`,
    `fp.isNeCompute = true`! -/
theorem emitNeConvTask_verifyConvTaskMulti_sound
    (target : Target) (h w cin cout ocg shPref shMax th : Nat)
    (srcStageBase resStageBase kernelBaseOff chunkSize totalWords : Nat)
    (act : ConvActivation) (biasInKernel : Bool)
    (kSlot inSlot outSlot : UInt8)
    (kSec : SectionInfo) (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hH : 1 ≤ h ∧ h ≤ 65535) (hW : 1 ≤ w ∧ w ≤ 65535)
    (hCin : 1 ≤ cin ∧ cin ≤ 65535)
    (hOcg : ocg ≤ 4)
    (hCout : 2 ≤ cout ∧ cout ≤ target.profile.conv1x1MaxCout 0 ocg)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hTh : 1 ≤ th ∧ th ≤ h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarK : resolveBarTarget info kSlot = .ok (.kernel kSec))
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hReloc : info.relocPatchOffsets.contains (payloadOff regKernelBaseLo).toUInt32 = true)
    (hKernBaseU32 : kernelBaseOff ≤ maxU32Nat)
    (hChunk : chunkSize > 0 ∧ chunkSize % 64 = 0 ∧ chunkSize ≤ maxKernelChunkBytes ∧
      alignUp (2 * cout * (cin + (if biasInKernel then 1 else 0))) 64 ≤ chunkSize ∧
      kernelBaseOff + chunkSize ≤ kSec.size.toNat)
    (hInDir : inSurf.direction = .input) (hInN : inSurf.n = 1)
    (hInC : cin ≤ inSurf.channels.toNat) (hInH : h ≤ inSurf.height.toNat ∧ inSurf.height.toNat ≤ 65535)
    (hInW : inSurf.width.toNat = w)
    (hOutDir : outSurf.direction = .output) (hOutN : outSurf.n = 1)
    (hOutC : cout ≤ outSurf.channels.toNat) (hOutH : h ≤ outSurf.height.toNat)
    (hOutW : outSurf.width.toNat = w)
    (hInCap : cin * (h * alignUp (2 * w) 64) ≤ min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutCap : cout * (h * alignUp (2 * w) 64) ≤ min outSurf.span.toNat outSurf.sect.size.toNat)
    (hDmaU32 : h * alignUp (2 * w) 64 ≤ maxU32Nat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := (128 : Nat) >>> shPref
      let chs := 2 * min (alignUp w 8) (max stripW 32)
      let srcRow := cin * chs
      let sz1 := th * srcRow
      let direct := target.profile.directThreshold 0 shMax ≥ min 32 w
      let dchs := 2 * min (alignUp w 8) (max stripW 32)
      let resRow := cout * dchs
      let szRes := if direct then ((1 : Nat) <<< ocg) * 512 else th * resRow
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase)) :
    let direct : Bool := decide (target.profile.directThreshold 0 shMax ≥ min 32 w)
    let sh : ConvSpec := {
      kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same
    }
    let t : Tiling := {
      logNE := 0, f := 0, fat := 0, ocg := ocg, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let cp : ConvTaskPlan := {
      shape := sh, tiling := t, direct := direct,
      srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let packed : PackedKernel := {
      bytes := ByteArray.empty, slots := #[{ slot := 0, offset := 0, size := chunkSize }],
      biasInKernel := biasInKernel, scalarBiasBits := 0, lutPayload := none
    }
    let shIn4 : Shape4D := { n := 1, c := cin, h := h, w := w }
    let shOut4 : Shape4D := { n := 1, c := cout, h := h, w := w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "conv1x1", logicalId := "conv1x1", opKind := "neConv",
        engine := .ne, isNeCompute := true,
        op := .neConv 1 1 1 1 .same .dense cin cout (.fp16 ByteArray.empty) none act none 0 "conv",
        tilePlan := .neConv cp none biasInKernel, inputs := #[0], output := 1, outShape := shOut4
      },
      src1Storage := .surface 0 .input inSlot 0 {} shIn4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} shOut4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      packedKernel? := some packed, packedQuantKernel? := none, kernelBaseOff := kernelBaseOff
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitNeConvTask target 1 kSlot pt sync act cp = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 1 true true 0 none none = .ok hdr ∧
      verifyConvTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neConv ∧ fp.engine = .ne ∧ fp.isNeCompute = true ∧ fp.taskIndex = 0 := by
  by_cases hDir : decide (target.profile.directThreshold 0 shMax ≥ min 32 w) = true
  · exact emitNeConvTask_verifyConvTaskMulti_direct target h w cin cout ocg shPref shMax th
      srcStageBase resStageBase kernelBaseOff chunkSize totalWords act biasInKernel
      kSlot inSlot outSlot kSec inSurf outSurf info payloadOff hTgt hH hW hCin hOcg hCout hSh hTh hWords
      hBar0 hBarK hBarIn hBarOut hReloc hKernBaseU32 hChunk hInDir hInN hInC hInH hInW
      hOutDir hOutN hOutC hOutH hOutW hInCap hOutCap hDmaU32 hSrcBase64 hResBase64 hL2Fit hDir
  · exact emitNeConvTask_verifyConvTaskMulti_staged target h w cin cout ocg shPref shMax th
      srcStageBase resStageBase kernelBaseOff chunkSize totalWords act biasInKernel
      kSlot inSlot outSlot kSec inSurf outSurf info payloadOff hTgt hH hW hCin hOcg hCout hSh hTh hWords
      hBar0 hBarK hBarIn hBarOut hReloc hKernBaseU32 hChunk hInDir hInN hInC hInH hInW
      hOutDir hOutN hOutC hOutH hOutW hInCap hOutCap hDmaU32 hSrcBase64 hResBase64 hL2Fit (Bool.eq_false_iff.mpr hDir)

end Vane.Proofs.C5WholePass
