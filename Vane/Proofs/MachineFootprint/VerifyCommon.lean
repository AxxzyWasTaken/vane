module

public import Vane.Spec.Machine
import all Vane.Verify
import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.ProofHelpers

public section

/-!
# Verifier Extraction Core

Slim shared core for per-op-family footprint containment proofs:
definitional mirrors of `Vane.Verify` surface/base-pair helpers, monadic
inversion combinators, and common verifier port/dimension/DMA-header/L2-port
extraction lemmas shared across all task families.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Surface Index Mirror & Monadic Inversion Combinators
-- ============================================================================

/-- Definitional mirror of `Vane.Verify`'s private `findSurfaceIndex`. -/
@[expose] def myFindSurfaceIndex (info : HwxInfo) (surf : ValidatedSurface) : Nat := Id.run do
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.sect.addr == surf.sect.addr then
      return i
  return 0

/-- Surface-to-`BarResource` map definitionally matching `Vane.Verify`. -/
@[expose] def mySurfRes (info : HwxInfo) (s : ValidatedSurface) : BarResource :=
  BarResource.surface (myFindSurfaceIndex info s) s.shortName

theorem ex_throw_ite {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r :=
  ProofHelpers.except_ite_throw_ok h

theorem ex_throw_ite_prop {α : Type} {p : Prop} [Decidable p]
    {e : String} {k : Unit → Except String α} {r : α}
    (h : (if p then throw e >>= k else k ()) = .ok r) :
    ¬ p ∧ k () = .ok r :=
  ProofHelpers.except_ite_prop_throw_ok h

theorem ex_bind_2 {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {k : α1 → α2 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; k x1 x2) = .ok b) :
    ∃ x1 x2, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ k x1 x2 = .ok b :=
  ProofHelpers.except_bind_2 h

theorem ex_bind_3 {α1 α2 α3 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {k : α1 → α2 → α3 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; k x1 x2 x3) = .ok b) :
    ∃ x1 x2 x3, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ k x1 x2 x3 = .ok b :=
  ProofHelpers.except_bind_3 h

theorem ex_bind_4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {k : α1 → α2 → α3 → α4 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; k x1 x2 x3 x4) = .ok b) :
    ∃ x1 x2 x3 x4, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ k x1 x2 x3 x4 = .ok b :=
  ProofHelpers.except_bind_4 h

theorem ex_bind_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; k x1 x2 x3 x4 x5) = .ok b) :
    ∃ x1 x2 x3 x4 x5, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ k x1 x2 x3 x4 x5 = .ok b :=
  ProofHelpers.except_bind_5 h

theorem ex_bind_6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; let x6 ← m6 x1 x2 x3 x4 x5; k x1 x2 x3 x4 x5 x6) = .ok b) :
    ∃ x1 x2 x3 x4 x5 x6, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ m6 x1 x2 x3 x4 x5 = .ok x6 ∧ k x1 x2 x3 x4 x5 x6 = .ok b :=
  ProofHelpers.except_bind_6 h

theorem ex_throw_ite_2 {β : Type} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ k = .ok b :=
  ProofHelpers.except_ite_throw_2 h

theorem ex_throw_ite_3 {β : Type} {c1 c2 c3 : Bool} {e1 e2 e3 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ k = .ok b :=
  ProofHelpers.except_ite_throw_3 h

theorem ex_throw_ite_4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      if c4 then throw e4
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_throw_ite h
  have ⟨h2, h3, h4, h⟩ := ex_throw_ite_3 h
  exact ⟨h1, h2, h3, h4, h⟩

theorem ex_ite_err_2 {β : Type} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then Except.error e1
      if c2 then Except.error e2
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_ite_err h
  have ⟨h2, h⟩ := ex_ite_err h
  exact ⟨h1, h2, h⟩

theorem ex_ite_err_3 {β : Type} {c1 c2 c3 : Bool} {e1 e2 e3 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then Except.error e1
      if c2 then Except.error e2
      if c3 then Except.error e3
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_ite_err h
  have ⟨h2, h3, h⟩ := ex_ite_err_2 h
  exact ⟨h1, h2, h3, h⟩

theorem ex_ite_err_4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then Except.error e1
      if c2 then Except.error e2
      if c3 then Except.error e3
      if c4 then Except.error e4
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_ite_err h
  have ⟨h2, h3, h4, h⟩ := ex_ite_err_3 h
  exact ⟨h1, h2, h3, h4, h⟩

-- ============================================================================
-- 2. Register, BAR Target, Stage Range, and Array Push Helpers
-- ============================================================================

theorem reg_eq_find {ws : Array DecodedWrite} {addr : Nat} {name : String} {v : UInt32}
    (h : reg ws addr name = .ok v) :
    ∃ w, ws.find? (fun w => w.byteAddr == addr) = some w ∧ w.value = v := by
  unfold reg at h
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf] at h
  | some w => simp [hf] at h; exact ⟨w, rfl, h⟩

theorem myRequireDecodedWrite_ok {ws : Array DecodedWrite} {addr : Nat} {lbl : String}
    {w : DecodedWrite}
    (h : (match ws.find? (fun w => w.byteAddr == addr) with
          | some w => pure w
          | none => (throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite)) = .ok w) :
    ws.find? (fun w => w.byteAddr == addr) = some w := by
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some w0 => simp [hf, pure, Except.pure] at h; subst h; rfl

private theorem array_find?_eq_some_of_mem_addr {arr : Array ValidatedSurface} {vm : UInt64} {s : ValidatedSurface}
    (hf : arr.find? (fun x => x.sect.addr == vm) = some s) :
    arr.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  have hp := Array.find?_some hf
  have heq : s.sect.addr = vm := by simpa using hp
  rw [heq]; exact hf

theorem resolveBarTarget_surface_find {info : HwxInfo} {slot : UInt8} {s : ValidatedSurface}
    (h : resolveBarTarget info slot = .ok (.surface s)) :
    info.surfaces.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  unfold resolveBarTarget at h
  obtain ⟨vm, _, h⟩ := ex_bind_mf h
  cases h0 : (vm == 0) with
  | true => simp [h0, pure, Except.pure] at h
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : info.surfaces.find? (fun x => x.sect.addr == vm) with
    | some surf =>
      simp only [hf, pure, Except.pure] at h
      cases h
      exact array_find?_eq_some_of_mem_addr hf
    | none =>
      simp only [hf] at h
      have hRest : ∀ (k : Except String BarTarget),
          (match info.scratchSection with
           | some sSec => if (sSec.addr == vm) = true then pure (BarTarget.scratch sSec) else k
           | _ => k) = .ok (.surface s) → k = .ok (.surface s) := by
        intro k hk
        cases hs : info.scratchSection with
        | none => rw [hs] at hk; exact hk
        | some sSec =>
          rw [hs] at hk; dsimp only at hk
          cases hEq : (sSec.addr == vm) with
          | true => simp [hEq, pure, Except.pure] at hk
          | false => simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hk; exact hk
      have hFail : (throw s!"BAR slot {slot} VM base {toHex vm.toNat} matches no HWX surface, kernel, or scratch section" :
          Except String BarTarget) = .ok (.surface s) := by
        cases hk : info.kernelSection with
        | none => rw [hk] at h; exact hRest _ h
        | some kSec =>
          rw [hk] at h; dsimp only at h
          cases hEq : (kSec.addr == vm) with
          | true => simp [hEq, pure, Except.pure] at h
          | false => simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h; exact hRest _ h
      cases hFail

@[expose] def myRequireDecodedWrite (writes : Array DecodedWrite) (addr : Nat) (label : String) :
    Except String DecodedWrite :=
  match writes.find? (fun w => w.byteAddr == addr) with
  | some w => pure w
  | none => throw s!"missing required register {label} ({toHex addr})"

@[expose] def myResolveBasePair (info : HwxInfo) (writes : Array DecodedWrite)
    (loAddr hiAddr : Nat) (loName hiName prefixMsg : String) :
    Except String (UInt8 × BarTarget × Nat × Nat) := do
  let wLo ← myRequireDecodedWrite writes loAddr loName
  let wHi ← myRequireDecodedWrite writes hiAddr hiName
  let some loSlot := wLo.barSlot
    | throw s!"{prefixMsg}: {loName} ({toHex loAddr}) must carry a BAR slot"
  let some hiSlot := wHi.barSlot
    | throw s!"{prefixMsg}: {hiName} ({toHex hiAddr}) must carry a BAR slot"
  if loSlot != hiSlot then
    throw s!"{prefixMsg}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
  let target ← resolveBarTarget info loSlot
  let fullOff : Nat := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  pure (loSlot, target, fullOff, wLo.payloadOffset)

theorem myResolveBasePair_ok {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr : Nat} {loName hiName prefixMsg : String}
    {slot : UInt8} {tgt : BarTarget} {off pOff : Nat}
    (h : myResolveBasePair info ws loAddr hiAddr loName hiName prefixMsg = .ok (slot, tgt, off, pOff)) :
    ∃ wLo wHi,
      ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      off = (wHi.value.toNat <<< 32) ||| wLo.value.toNat := by
  unfold myResolveBasePair at h
  obtain ⟨wLo, wHi, hLo, hHi, h⟩ := ex_bind_2 h
  have hfLo := myRequireDecodedWrite_ok hLo
  have hfHi := myRequireDecodedWrite_ok hHi
  cases hSLo : wLo.barSlot with
  | none => simp [hSLo, throw, throwThe, MonadExceptOf.throw] at h
  | some loS =>
    simp only [hSLo] at h
    cases hSHi : wHi.barSlot with
    | none => simp [hSHi, throw, throwThe, MonadExceptOf.throw] at h
    | some hiS =>
      simp only [hSHi] at h
      have ⟨hNe, h⟩ := ex_throw_ite h
      have hSEq : loS = hiS := by simpa using hNe
      obtain ⟨tgt0, hRes, hPure⟩ := ex_bind_mf h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨rfl, rfl, rfl, _⟩
      exact ⟨wLo, wHi, hfLo, hfHi, hSLo, by rw [hSHi, ← hSEq], hRes, rfl⟩

theorem checkStageRange_ok {lo size : Nat} {label : String} {r : L2Range}
    (h : checkStageRange lo size label = .ok r) : r = { lo := lo, hi := lo + size } := by
  unfold checkStageRange at h
  have ⟨_, _, h⟩ := ex_ite_err_2 h
  have ⟨_, h⟩ := ex_ite_prop_err h
  cases h; rfl

theorem mem_toList_push_right {α : Type} (arr : Array α) (x : α) :
    x ∈ (arr.push x).toList := by
  simp [Array.toList_push]

theorem mem_toList_push_left {α : Type} {arr : Array α} {x y : α}
    (h : x ∈ arr.toList) : x ∈ (arr.push y).toList := by
  simp [Array.toList_push, h]

theorem decodeTh_extract {ws : Array DecodedWrite} {h th : Nat}
    (hOk : decodeTh ws h = .ok th) :
    ∃ wTh thU,
      ws.find? (fun x => x.byteAddr == regTH) = some wTh ∧
      decodeFieldChecked (dim16Layout "TH") wTh.value "val" = .ok thU ∧
      th = thU.toNat := by
  unfold decodeTh at hOk
  obtain ⟨tV, thU, hT, hTh, hOk⟩ := ex_bind_2 hOk
  obtain ⟨wTh, hfTh, rfl⟩ := reg_eq_find hT
  have ⟨_, hOk⟩ := ex_ite_err (k := fun _ => pure thU.toNat) hOk
  cases hOk
  exact ⟨wTh, thU, hfTh, hTh, rfl⟩

-- ============================================================================
-- 3. Shared Verifier Phase Extractors (Used Across All Op Families)
-- ============================================================================

/-- Elimination lemma for `Vane.Verify.vDecodeResPortCfg`. -/
theorem vDecodeResPortCfg_ok {word : UInt32} {isFirst isLast : Bool} {prefixMsg : String}
    {resIsL2 direct : Bool}
    (h : vDecodeResPortCfg word isFirst isLast prefixMsg = .ok (resIsL2, direct)) :
    ∃ mode directU,
      decodeFieldChecked resCfgMultiLayout word "mode" = .ok mode ∧
      decodeFieldChecked resCfgMultiLayout word "direct" = .ok directU ∧
      resIsL2 = (mode == portModeL2) ∧ direct = (directU == 1) := by
  unfold vDecodeResPortCfg at h
  obtain ⟨mode, directU, _, _, _, _, hMode, hDir, _, _, _, _, h⟩ := ex_bind_6 h
  obtain ⟨_, _, _, _, h⟩ := ex_bind_2 h
  have ⟨_, _, _, _, h⟩ := ex_throw_ite_4 h
  have ⟨_, h⟩ := ex_throw_ite h
  cases isFirst <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at h
     have ⟨_, h⟩ := ex_throw_ite h
     cases h
     exact ⟨mode, directU, hMode, hDir, rfl, rfl⟩)

/-- Elimination lemma for `Vane.Verify.vDecodeSrcPortCfg`. -/
theorem vDecodeSrcPortCfg_ok
    {regName : String} {word : UInt32}
    {isFirst hasPriorNe hasPriorPe : Bool} {prefixMsg : String} {cfg : DecodedSrcPortCfg}
    (h : vDecodeSrcPortCfg regName word isFirst hasPriorNe hasPriorPe prefixMsg = .ok cfg) :
    ∃ mode,
      decodeFieldChecked (portCfgMultiLayout regName) word "mode" = .ok mode ∧
      cfg.isL2 = (mode == portModeL2) := by
  unfold vDecodeSrcPortCfg at h
  obtain ⟨mode, _, _, _, _, _, hMode, _, _, _, _, _, h⟩ := ex_bind_6 h
  obtain ⟨_, _, _, _, _, _, h⟩ := ex_bind_3 h
  have ⟨_, _, h⟩ := ex_throw_ite_2 h
  cases isFirst with
  | true =>
    simp only [↓reduceIte] at h
    have ⟨hNotL2, _, h⟩ := ex_throw_ite_2 h
    cases h; exact ⟨mode, hMode, hNotL2.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    cases hm : (mode == portModeL2) with
    | true =>
      simp only [hm, ↓reduceIte] at h
      have ⟨_, _, _, _, h⟩ := ex_throw_ite_4 h
      have ⟨_, h⟩ := ex_throw_ite h
      cases h; exact ⟨mode, hMode, hm.symm⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, _, _, _, h⟩ := ex_throw_ite_4 h
      have ⟨_, _, h⟩ := ex_throw_ite_2 h
      cases h; exact ⟨mode, hMode, hm.symm⟩

/-- Elimination lemma for `Vane.Verify.vDecodeStdPortCfgs`. -/
theorem vDecodeStdPortCfgs_ok {ws : Array DecodedWrite}
    {isFirst isLast hasPriorNe hasPriorPe : Bool} {taskLabel prefixMsg : String}
    {src1Cfg : DecodedSrcPortCfg} {resIsL2 direct : Bool}
    (h : vDecodeStdPortCfgs ws isFirst isLast hasPriorNe hasPriorPe taskLabel prefixMsg =
          .ok (src1Cfg, resIsL2, direct)) :
    ∃ wSrc1Cfg m1V wResCfg mResV dirU,
      ws.find? (fun w => w.byteAddr == regSrc1Cfg) = some wSrc1Cfg ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1V ∧
      src1Cfg.isL2 = (m1V == portModeL2) ∧
      ws.find? (fun w => w.byteAddr == regResCfg) = some wResCfg ∧
      decodeFieldChecked resCfgMultiLayout wResCfg.value "mode" = .ok mResV ∧
      decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU ∧
      resIsL2 = (mResV == portModeL2) ∧ direct = (dirU == 1) := by
  unfold vDecodeStdPortCfgs at h
  obtain ⟨wS1, s1, ⟨⟩, wR, ⟨rL2, dir⟩, hS1W, hS1, _, hRW, hR, hP⟩ := ex_bind_5 h
  cases hP
  obtain ⟨m1V, hm1V, hS1L2⟩ := vDecodeSrcPortCfg_ok hS1
  obtain ⟨mResV, dirU, hmResV, hDirU, hRL2, hDir⟩ := vDecodeResPortCfg_ok hR
  exact ⟨wS1, m1V, wR, mResV, dirU, myRequireDecodedWrite_ok hS1W, hm1V, hS1L2,
    myRequireDecodedWrite_ok hRW, hmResV, hDirU, hRL2, hDir⟩

/-- Elimination lemma for `Vane.Verify.vDecodeCommonDims`. -/
theorem vDecodeCommonDims_ok {ws : Array DecodedWrite} {d : DecodedCommonDims}
    (h : vDecodeCommonDims ws = .ok d) :
    ∃ wWin winU wHin hinU wCin wWout woutU wHout houtU wCout wTH thU,
      ws.find? (fun w => w.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ d.win = winU.toNat ∧
      ws.find? (fun w => w.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ d.hin = hinU.toNat ∧
      ws.find? (fun w => w.byteAddr == regCin) = some wCin ∧ d.cin = wCin.value.toNat ∧
      ws.find? (fun w => w.byteAddr == regWout) = some wWout ∧
      decodeFieldChecked (dim16Layout "Wout") wWout.value "val" = .ok woutU ∧ d.wout = woutU.toNat ∧
      ws.find? (fun w => w.byteAddr == regHout) = some wHout ∧
      decodeFieldChecked (dim16Layout "Hout") wHout.value "val" = .ok houtU ∧ d.hout = houtU.toNat ∧
      ws.find? (fun w => w.byteAddr == regCout) = some wCout ∧ d.cout = wCout.value.toNat ∧
      ws.find? (fun w => w.byteAddr == regTH) = some wTH ∧
      decodeFieldChecked (dim16Layout "TH") wTH.value "val" = .ok thU ∧ d.th = thU.toNat := by
  unfold vDecodeCommonDims at h
  obtain ⟨wWin, wHin, wCin, wWout, wHout, wCout, hWinW, hHinW, hCinW, hWoutW, hHoutW, hCoutW, h⟩ := ex_bind_6 h
  obtain ⟨wTH, winU, hinU, woutU, houtU, thU, hThW, hWinU, hHinU, hWoutU, hHoutU, hThU, hP⟩ := ex_bind_6 h
  cases hP
  exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout, wTH, thU,
    myRequireDecodedWrite_ok hWinW, hWinU, rfl, myRequireDecodedWrite_ok hHinW, hHinU, rfl,
    myRequireDecodedWrite_ok hCinW, rfl, myRequireDecodedWrite_ok hWoutW, hWoutU, rfl,
    myRequireDecodedWrite_ok hHoutW, hHoutU, rfl, myRequireDecodedWrite_ok hCoutW, rfl,
    myRequireDecodedWrite_ok hThW, hThU, rfl⟩

private theorem vResolveDmaPort_ok
    {info : HwxInfo} {ws : Array DecodedWrite}
    {isL2 isOutput forbidScratch requireSingleBatch : Bool}
    {loAddr hiAddr : Nat} {loName hiName baseName l2Reason prefixMsg : String}
    {omittedRegs : Array (Nat × String)}
    {checkSurface : UInt8 → ValidatedSurface → Except String Unit}
    {rTgt : Option (UInt8 × BarTarget × Nat)}
    (h : vResolveDmaPort info ws isL2 isOutput forbidScratch requireSingleBatch
          loAddr hiAddr loName hiName baseName l2Reason prefixMsg omittedRegs checkSurface = .ok rTgt) :
    (isL2 = true → rTgt = none) ∧
    (isL2 = false →
      ∃ slot tgt off wLo wHi,
        rTgt = some (slot, tgt, off) ∧
        ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
        ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) := by
  unfold vResolveDmaPort at h
  cases hL : isL2 with
  | true =>
    simp only [hL, ↓reduceIte] at h
    obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf h
    cases hP
    exact ⟨fun _ => rfl, fun hc => by cases hc⟩
  | false =>
    simp only [hL, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨slot, tgt, off, _⟩, hBp, h⟩ := ex_bind_mf h
    obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
    cases tgt with
    | surface s =>
      dsimp -zeta only at h
      have ⟨_, _, h⟩ := ex_throw_ite_2 h
      obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf h
      cases hP
      exact ⟨(fun hc => by cases hc), fun _ => ⟨slot, .surface s, off, wLo, wHi, rfl, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩⟩
    | scratch sc =>
      dsimp -zeta only at h
      have ⟨_, h⟩ := ex_throw_ite h
      cases forbidScratch with
      | true =>
        simp only [↓reduceIte] at h
        cases isOutput <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact ⟨(fun hc => by cases hc), fun _ => ⟨slot, .scratch sc, off, wLo, wHi, rfl, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩⟩
    | kernel _ => simp [throw, throwThe, MonadExceptOf.throw] at h
    | configZero => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem vResolveDmaPort_match
    {info : HwxInfo} {ws : Array DecodedWrite}
    {isL2 isOutput forbidScratch requireSingleBatch : Bool}
    {loAddr hiAddr : Nat} {loName hiName baseName l2Reason prefixMsg : String}
    {omittedRegs : Array (Nat × String)}
    {checkSurface : UInt8 → ValidatedSurface → Except String Unit}
    {mV : UInt32} {portBase : Nat} {portTgt : MemTarget}
    {rTgt : Option (UInt8 × BarTarget × Nat)}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hRes : vResolveDmaPort info ws isL2 isOutput forbidScratch requireSingleBatch
          loAddr hiAddr loName hiName baseName l2Reason prefixMsg omittedRegs checkSurface = .ok rTgt)
    (hDmaEx : mV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
        ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s =>
          if isOutput then portTgt = .outputSurf s.sect.addr s.span.toNat
          else portTgt = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False) :
    (isL2 = true → rTgt = none) ∧
    (isL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      portBase = off ∧
      match tgt with
      | .surface s =>
        if isOutput then portTgt = .outputSurf s.sect.addr s.span.toNat
        else portTgt = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => portTgt = .scratch sc.size.toNat
      | _ => False) := by
  obtain ⟨hL2, hDma⟩ := vResolveDmaPort_ok hRes
  refine ⟨hL2, fun hF => ?_⟩
  obtain ⟨slot, tgt, off, wLo, wHi, hEq, hfLo, hfHi, hSLo, _, hResT, hOff⟩ := hDma hF
  have hNe : mV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hIsL2.symm.trans hF)
  obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', _, hResT', hB, hTgtMatch⟩ := hDmaEx hNe
  rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
  rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
  exact ⟨slot, tgt, off, hEq, hResT, hB.trans hOff.symm, hTgtMatch⟩

theorem vResolveSrc1Port_match
    {info : HwxInfo} {ws : Array DecodedWrite}
    {isL2 isFirst requireSingleBatch hasDStride hasNStride : Bool}
    {l2Reason prefixMsg : String}
    {checkSurface : UInt8 → ValidatedSurface → Except String Unit}
    {mV : UInt32} {portBase : Nat} {portTgt : MemTarget}
    {rTgt : Option (UInt8 × BarTarget × Nat)}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hRes : vResolveSrc1Port info ws isL2 isFirst requireSingleBatch hasDStride hasNStride
          l2Reason prefixMsg checkSurface = .ok rTgt)
    (hDmaEx : mV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regSrc1BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc1BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => portTgt = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False) :
    (isL2 = true → rTgt = none) ∧
    (isL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      portBase = off ∧
      match tgt with
      | .surface s => portTgt = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => portTgt = .scratch sc.size.toNat
      | _ => False) :=
  vResolveDmaPort_match (isOutput := false) hIsL2 hRes hDmaEx

theorem vResolveSrc2Port_match
    {info : HwxInfo} {ws : Array DecodedWrite}
    {isL2 isFirst requireSingleBatch : Bool}
    {l2Reason prefixMsg : String}
    {checkSurface : UInt8 → ValidatedSurface → Except String Unit}
    {mV : UInt32} {portBase : Nat} {portTgt : MemTarget}
    {rTgt : Option (UInt8 × BarTarget × Nat)}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hRes : vResolveSrc2Port info ws isL2 isFirst requireSingleBatch
          l2Reason prefixMsg checkSurface = .ok rTgt)
    (hDmaEx : mV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regSrc2BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc2BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => portTgt = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False) :
    (isL2 = true → rTgt = none) ∧
    (isL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      portBase = off ∧
      match tgt with
      | .surface s => portTgt = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => portTgt = .scratch sc.size.toNat
      | _ => False) :=
  vResolveDmaPort_match (isOutput := false) hIsL2 hRes hDmaEx

theorem vResolveResPort_match
    {info : HwxInfo} {ws : Array DecodedWrite}
    {isL2 isLast requireSingleBatch hasDStride hasNStride : Bool}
    {l2Reason prefixMsg : String}
    {checkSurface : UInt8 → ValidatedSurface → Except String Unit}
    {mV : UInt32} {portBase : Nat} {portTgt : MemTarget}
    {rTgt : Option (UInt8 × BarTarget × Nat)}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hRes : vResolveResPort info ws isL2 isLast requireSingleBatch hasDStride hasNStride
          l2Reason prefixMsg checkSurface = .ok rTgt)
    (hDmaEx : mV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => portTgt = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False) :
    (isL2 = true → rTgt = none) ∧
    (isL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      portBase = off ∧
      match tgt with
      | .surface s => portTgt = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => portTgt = .scratch sc.size.toNat
      | _ => False) :=
  vResolveDmaPort_match (isOutput := true) hIsL2 hRes hDmaEx

theorem vDmaTargetInfo_surface_res (info : HwxInfo) (s : ValidatedSurface) :
    (vDmaTargetInfo info (.surface s)).1 = mySurfRes info s := by rfl

theorem vDmaTargetInfo_scratch_res (info : HwxInfo) (sc : SectionInfo) :
    (vDmaTargetInfo info (.scratch sc)).1 = .scratch := by rfl

theorem vVerifySrcDmaHeader_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {tgt : BarTarget}
    {depAddr cfgAddr fmtAddr : Nat} {depName cfgName fmtName : String}
    {taskId : Nat} {isFirst : Bool} {prefixMsg : String}
    {dk dd cap : Nat} {resId : BarResource} {isSurf : Bool} {lbl : String}
    (h : vVerifySrcDmaHeader info ws tgt depAddr cfgAddr fmtAddr depName cfgName fmtName taskId isFirst prefixMsg =
          .ok (dk, dd, resId, cap, isSurf, lbl)) :
    (resId, cap, isSurf, lbl) = vDmaTargetInfo info tgt := by
  unfold vVerifySrcDmaHeader at h
  obtain ⟨⟨_, _⟩, _, _, _, h⟩ := ex_bind_2 h
  have ⟨_, h⟩ := ex_throw_ite h
  cases h; rfl

theorem vVerifyResDmaHeader_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {tgt : BarTarget}
    {taskId : Nat} {direct : Bool} {prefixMsg : String}
    {resId : BarResource} {cap : Nat} {isSurf : Bool} {lbl : String}
    (h : vVerifyResDmaHeader info ws tgt taskId direct prefixMsg = .ok (resId, cap, isSurf, lbl)) :
    (resId, cap, isSurf, lbl) = vDmaTargetInfo info tgt := by
  unfold vVerifyResDmaHeader at h
  obtain ⟨czTgt, _, h⟩ := ex_bind_mf h
  extract_lets -underBinder +onlyGivenNames jpCz at h
  have hCz : jpCz () = .ok (resId, cap, isSurf, lbl) := by
    cases czTgt <;> first | exact h | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  dsimp -zeta only [jpCz] at hCz
  obtain ⟨_, _, h⟩ := ex_bind_mf hCz
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨_, _, _, _, _, _, h⟩ := ex_bind_3 h
  have ⟨_, _, _, h⟩ := ex_throw_ite_3 h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-- Soundness extraction for `Vane.Verify.vVerifySrcL2Port`. -/
theorem vVerifySrcL2Port_ok
    {ws : Array DecodedWrite} {isL2 exactL2 alignStage64 : Bool}
    {c h w expStgChs expRowA expRowB stageRows : Nat}
    {baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat}
    {baseName chsName rowName rowAName rowBName l2Reason prefixMsg stgChsDetail : String}
    {roleL2 roleStg : L2AccessRole} {minAntiHang? : Option Nat}
    {acc : VerifiedL2Access}
    (hOk : vVerifySrcL2Port ws isL2 exactL2 alignStage64 c h w expStgChs expRowA expRowB stageRows
            baseAddr chsAddr rowAddr rowAAddr rowBAddr
            baseName chsName rowName rowAName rowBName l2Reason prefixMsg
            roleL2 roleStg minAntiHang? stgChsDetail = .ok acc) :
    ∃ wBase wChs wRow,
      ws.find? (fun x => x.byteAddr == baseAddr) = some wBase ∧
      ws.find? (fun x => x.byteAddr == chsAddr) = some wChs ∧
      ws.find? (fun x => x.byteAddr == rowAddr) = some wRow ∧
      (isL2 = true →
        (exactL2 = true → wRow.value.toNat = c * (2 * alignUp w 8)) ∧
        acc = { lo := wBase.value.toNat
                hi := wBase.value.toNat + alignUp (h * wRow.value.toNat) 64
                isWrite := false, role := roleL2 }) ∧
      (isL2 = false →
        acc = { lo := wBase.value.toNat
                hi := wBase.value.toNat + (if alignStage64 then alignUp (stageRows * wRow.value.toNat) 64 else stageRows * wRow.value.toNat)
                isWrite := true, role := roleStg }) := by
  unfold vVerifySrcL2Port at hOk
  obtain ⟨wBase, wChs, wRow, hBW, hCW, hRW, hOk⟩ := ex_bind_3 hOk
  refine ⟨wBase, wChs, wRow, myRequireDecodedWrite_ok hBW, myRequireDecodedWrite_ok hCW, myRequireDecodedWrite_ok hRW, ?_, ?_⟩
  · intro hL2
    simp only [hL2, ↓reduceIte] at hOk
    obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
    cases hEx : exactL2 with
    | true =>
      simp only [hEx, ↓reduceIte] at hOk
      have ⟨_, hRowEq, hP⟩ := ex_throw_ite_2 hOk
      have hRV : wRow.value.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
      cases hP
      exact ⟨fun _ => hRV, by rw [hRV]; rfl⟩
    | false =>
      simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hOk
      have ⟨_, _, hP⟩ := ex_throw_ite_2 hOk
      cases hP
      exact ⟨(by intro hc; cases hc), rfl⟩
  · intro hL2
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
    cases minAntiHang? with
    | none =>
      dsimp -zeta only at hOk
      have ⟨_, _, _, hP⟩ := ex_throw_ite_3 hOk
      cases hP
      cases alignStage64 <;> rfl
    | some _ =>
      have ⟨_, hOk⟩ := ex_throw_ite_prop hOk
      have ⟨_, _, _, hP⟩ := ex_throw_ite_3 hOk
      cases hP
      cases alignStage64 <;> rfl

/-- Soundness extraction for `Vane.Verify.vVerifyResL2Port`. -/
theorem vVerifyResL2Port_ok
    {ws : Array DecodedWrite}
    {resIsL2 direct expDirect exactDirect exactL2 alignStage64 checkDirectFloor : Bool}
    {cL2 hL2 wL2 cStg expStgChs directBytes stageRows : Nat}
    {l2Reason prefixMsg directLabel : String} {acc : VerifiedL2Access}
    (hOk : vVerifyResL2Port ws resIsL2 direct expDirect exactDirect exactL2 alignStage64
            cL2 hL2 wL2 cStg expStgChs directBytes stageRows
            l2Reason prefixMsg checkDirectFloor directLabel = .ok acc) :
    ∃ wBase,
      ws.find? (fun x => x.byteAddr == regResBase) = some wBase ∧
      (resIsL2 = true →
        ∃ wChs wRow,
          ws.find? (fun x => x.byteAddr == regResChanStride) = some wChs ∧
          ws.find? (fun x => x.byteAddr == regResRowStride) = some wRow ∧
          (exactL2 = true → wRow.value.toNat = cL2 * (2 * alignUp wL2 8)) ∧
          acc = { lo := wBase.value.toNat
                  hi := wBase.value.toNat + alignUp (hL2 * wRow.value.toNat) 64
                  isWrite := true, role := .resL2 }) ∧
      (resIsL2 = false → direct = true →
        acc = { lo := wBase.value.toNat
                hi := wBase.value.toNat + directBytes
                isWrite := true, role := .resStage }) ∧
      (resIsL2 = false → direct = false →
        ∃ wRow,
          ws.find? (fun x => x.byteAddr == regResRowStride) = some wRow ∧
          acc = { lo := wBase.value.toNat
                  hi := wBase.value.toNat + (if alignStage64 then alignUp (stageRows * wRow.value.toNat) 64 else stageRows * wRow.value.toNat)
                  isWrite := true, role := .resStage }) := by
  unfold vVerifyResL2Port at hOk
  obtain ⟨wBase, hBW, hOk⟩ := ex_bind_mf hOk
  refine ⟨wBase, myRequireDecodedWrite_ok hBW, ?_, ?_, ?_⟩
  · intro hL2
    simp only [hL2, ↓reduceIte] at hOk
    obtain ⟨⟨⟩, wChs, wRow, _, hCW, hRW, hOk⟩ := ex_bind_3 hOk
    refine ⟨wChs, wRow, myRequireDecodedWrite_ok hCW, myRequireDecodedWrite_ok hRW, ?_⟩
    cases hEx : exactL2 with
    | true =>
      simp only [hEx, ↓reduceIte] at hOk
      have ⟨_, hRowEq, hP⟩ := ex_throw_ite_2 hOk
      have hRV : wRow.value.toNat = cL2 * (2 * alignUp wL2 8) := bne_eq_false_iff_eq.mp hRowEq
      cases hP
      exact ⟨fun _ => hRV, by rw [hRV]; rfl⟩
    | false =>
      simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hOk
      have ⟨_, _, hP⟩ := ex_throw_ite_2 hOk
      cases hP
      exact ⟨(by intro hc; cases hc), rfl⟩
  · intro hL2 hDir
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_throw_ite hOk
    simp only [hDir, ↓reduceIte] at hOk
    obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf hOk
    cases hP; rfl
  · intro hL2 hDir
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_throw_ite hOk
    simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨_, wRow, _, _, _, hRW, _, _, hOk⟩ := ex_bind_4 hOk
    have ⟨_, _, _, _, hP⟩ := ex_throw_ite_4 hOk
    cases hP
    exact ⟨wRow, myRequireDecodedWrite_ok hRW, by cases alignStage64 <;> rfl⟩

end Vane.Proofs
