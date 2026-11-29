import Vane.Proofs.Hwx.Ranges
import Vane.Proofs.Hwx.PostLoop

/-!
# Facts about the final load-command-loop state and the `validateHwx` tail

Every field of the load-command loop's final state that `postLoopG` / `tailG` inspect, read off
`sF.erase = asFinal …`, and the resulting successful evaluation of the tail.
-/

namespace Vane.Proofs.HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

section Glue
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

/-- Number of sections before the first surface section (`__bss`?, `__text`, `__const`, `__kern_0`?). -/
def nSec0 : Nat := (if prog.scratch.isSome then 1 else 0) + 2 + (if prog.kernel.isSome then 1 else 0)

theorem final_early (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    sF.allSections = pushN (asK (BR := BR) (TD := TD) (SS := SS) prog bs L).allSections
      (fun i => surfSecOf prog bs L (nSec0 prog + i) i) prog.surfaces.size ∧
    sF.surfaceSegs = ssArr mkSS prog bs L (nSec0 prog) ∧
    sF.totalNonGuardVm = (Option.map UInt64.toNat L.scratchVmSize?).getD 0 + L.textVmSize + L.kernVmSize +
      ((List.range prog.surfaces.size).map (fun i => alignUp L.allocSizes[i]!.toNat pageSize)).sum ∧
    sF.pageZeroCount = 1 ∧ sF.textCount = 1 ∧
    sF.textSegFlags = (if prog.scratch.isSome then 4 else 0) ∧
    sF.textSection? = some (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) ∧
    sF.constSection? = some (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) ∧
    sF.kernSection? = kernSecOpt prog bs L ∧ sF.scratchSection? = scratchSecOf prog bs L ∧
    sF.scratchVmSize? = L.scratchVmSize? := by
  have hSE := asFinal_sameEarly mkBR mkTD mkSS prog bs L
  obtain ⟨e1, e2, _, _, _, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hSE
  have hK := asK_facts (BR := BR) (TD := TD) (SS := SS) prog bs L
  dsimp only at hK
  obtain ⟨k1, k2, k3, k4, _, _, _, k8, k9, k10, k11, k12, k13, k14⟩ := hK
  have hF := fvmAll_closed mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)
  dsimp only at hF
  obtain ⟨f1, f2, _, _, f5, _, f7, f8, f9, f10, f11, f12, f13, f14⟩ := hF
  have hSeg : asSeg mkSS prog bs L =
      fvmAll mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L) := rfl
  rw [hSeg] at e1 e2 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have g : ∀ {α : Type} (f : AS BR TD SS → α), f sF.erase = f (asFinal mkBR mkTD mkSS prog bs L) :=
    fun f => congrArg f hE
  have n0 : (asK (BR := BR) (TD := TD) (SS := SS) prog bs L).allSections.size = nSec0 prog := k1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := g AS.allSections; dsimp only [CS.erase] at this; rw [this, ← e2, f1, n0]
  · have := g AS.surfaceSegs; dsimp only [CS.erase] at this; rw [this, ← e14, f2, k8, n0]; rfl
  · have := g AS.totalNonGuardVm; dsimp only [CS.erase] at this; rw [this, ← e1, f5, k4]
  · have := g AS.pageZeroCount; dsimp only [CS.erase] at this; rw [this, ← e6, f7, k10]
  · have := g AS.textCount; dsimp only [CS.erase] at this; rw [this, ← e7, f8, k11]
  · have := g AS.textSegFlags; dsimp only [CS.erase] at this; rw [this, ← e8, f9, k12]
  · have := g AS.textSection?; dsimp only [CS.erase] at this; rw [this, ← e9, f10, k13]
  · have := g AS.constSection?; dsimp only [CS.erase] at this; rw [this, ← e10, f11, k14]
  · have := g AS.kernSection?; dsimp only [CS.erase] at this; rw [this, ← e11, f12, k9]
  · have := g AS.scratchSection?; dsimp only [CS.erase] at this; rw [this, ← e12, f13, k2]
  · have := g AS.scratchVmSize?; dsimp only [CS.erase] at this; rw [this, ← e13, f14, k3]

theorem final_late (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    sF.cursor = L.headerEnd ∧
    sF.symtab? = some (L.symoff.toUInt32, prog.surfaces.size.toUInt32, L.stroff.toUInt32, L.strtab.size.toUInt32) ∧
    sF.bufRefs = brArr mkBR prog bs L ∧ sF.tensorDescs = tdArr mkTD prog bs L ∧
    sF.progDescLoc? = some (L.progDescOff, L.progDesc.size) ∧
    sF.ident? = prog.ident ∧ sF.noteVer? = prog.noteVersion := by
  have hL := asFinal_late mkBR mkTD mkSS prog bs L
  dsimp only at hL
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hL
  have g : ∀ {α : Type} (f : AS BR TD SS → α), f sF.erase = f (asFinal mkBR mkTD mkSS prog bs L) :=
    fun f => congrArg f hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := g AS.cursor; dsimp only [CS.erase] at this; rw [this, l1]
  · have := g AS.symtab?; dsimp only [CS.erase] at this; rw [this, l2]
  · have := g AS.bufRefs; dsimp only [CS.erase] at this; rw [this, l3]; rfl
  · have := g AS.tensorDescs; dsimp only [CS.erase] at this; rw [this, l4]; rfl
  · have := g AS.progDescLoc?; dsimp only [CS.erase] at this; rw [this, l5]
  · have := g AS.ident?; dsimp only [CS.erase] at this; rw [this, l6]
  · have := g AS.noteVer?; dsimp only [CS.erase] at this; rw [this, l7]

theorem kernSecOpt_facts :
    (kernSecOpt prog bs L).map (·.addr) = L.kernVmAddr? ∧
    (∀ kb kAddr kOrd, prog.kernel = some kb → L.kernVmAddr? = some kAddr → L.kernOrdinal? = some kOrd →
      ∃ kSec, kernSecOpt prog bs L = some kSec ∧ kSec.addr = kAddr ∧ kSec.size = kb.size.toUInt64 ∧
        kSec.ordinal = kOrd) ∧
    (∀ kSec, kernSecOpt prog bs L = some kSec → ∃ kAddr, L.kernVmAddr? = some kAddr ∧ kSec.addr = kAddr) ∧
    (kernSecOpt prog bs L).isSome = prog.kernel.isSome := by
  have hK := L.hKernSpec
  unfold KernLayoutSpec at hK
  unfold kernSecOpt
  cases h0 : prog.kernel <;> cases h1 : L.kernVmAddr? <;> cases h2 : L.kernOrdinal? <;>
    simp only [h0, h1, h2] at hK ⊢ <;> (try (exfalso; simpa using hK))
  · refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp
  · rename_i kb kAddr kOrd
    refine ⟨rfl, fun kb' kAddr' kOrd' e1 e2 e3 => ?_, fun kSec e => ?_, rfl⟩
    · cases e1; cases e2; cases e3
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      unfold kernSecOf; rw [hK.2.2.2.2.2]; cases prog.scratch.isSome <;> rfl
    · cases e; exact ⟨kAddr, rfl, rfl⟩

theorem scratchSecOf_facts :
    (scratchSecOf prog bs L).isSome = prog.scratch.isSome ∧
    (scratchSecOf prog bs L).map (·.addr) = L.scratchVmAddr? ∧
    (∀ sSec, scratchSecOf prog bs L = some sSec → ∃ scAddr, L.scratchVmAddr? = some scAddr ∧ sSec.addr = scAddr) ∧
    (∀ sc sSec, prog.scratch = some sc → scratchSecOf prog bs L = some sSec → sSec.size = sc.size) := by
  have hSp := L.hScratchSpec
  unfold ScratchLayoutSpec at hSp
  unfold scratchSecOf
  cases h0 : prog.scratch <;> cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;>
    simp only [h0, h1, h2] at hSp ⊢ <;> (try (exfalso; simpa using hSp))
  · refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp
  · rename_i sc v a
    refine ⟨rfl, rfl, fun sSec e => ?_, fun sc' sSec e1 e2 => ?_⟩
    · cases e; exact ⟨a, rfl, rfl⟩
    · cases e1; cases e2; rfl

theorem pushN_foldl_vm (g : Nat → ValidatedSurface) (k : Nat) :
    (pushN #[] g k).foldl (fun acc s => acc + s.vmSize.toNat) 0 =
      ((List.range' 0 k).map (fun i => (g i).vmSize.toNat)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pushN, Array.foldl_push, ih, List.range'_concat, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.one_mul]

/-- The tail of `validateHwx` succeeds on the loop's final state, with the agreement facts. -/
theorem final_tail_ok (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    let VS := pushN #[] (vsElem prog bs L (nSec0 prog)) prog.surfaces.size
    ∃ info : HwxInfo,
      tailG bs prog.target prog.target.profile L.symoff.toUInt32 prog.surfaces.size.toUInt32 L.stroff.toUInt32
        L.strtab.size.toUInt32 sF.allSections VS (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0))
        (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) sF.kernSection? sF.scratchSection?
        sF.scratchVmSize? sF.progDescLoc? sF.scratchSection?.isSome sF.ident? sF.noteVer? = .ok info ∧
      info.surfaces = VS ∧ info.kernelSection = kernSecOpt prog bs L ∧
      info.scratchSection = scratchSecOf prog bs L ∧
      info.scratchUsable = prog.scratch.map (·.usable) ∧
      info.target = prog.target ∧ info.ident = prog.ident ∧ info.noteVersion = prog.noteVersion ∧
      info.surfaces.size = prog.surfaces.size ∧
      info.relocPatchOffsets = prog.relocations.map (·.patchOffset) ∧
      Vane.Verify.resolveBarTarget info Vane.Register.barSlotConfigZero = .ok .configZero ∧
      (∀ i, i < prog.surfaces.size →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + i.toUInt8) = .ok (.surface info.surfaces[i]!)) ∧
      (∀ kSec, info.kernelSection = some kSec →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + prog.surfaces.size.toUInt8) = .ok (.kernel kSec)) ∧
      (∀ sSec, info.scratchSection = some sSec →
        Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec)) ∧
      info.textSection = textSecOf prog bs L (if prog.scratch.isSome then 1 else 0) := by
  intro VS
  obtain ⟨e1, _, _, _, _, _, _, _, e9, e10, e11⟩ := final_early mkBR mkTD mkSS prog bs L sF hE
  obtain ⟨_, _, _, _, l5, l6, l7⟩ := final_late mkBR mkTD mkSS prog bs L sF hE
  obtain ⟨hk1, hk2, hk3, _⟩ := kernSecOpt_facts prog bs L
  obtain ⟨hs1, hs2, hs3, hs4⟩ := scratchSecOf_facts prog bs L
  have k1 := (asK_facts (BR := BR) (TD := TD) (SS := SS) prog bs L).1
  have hVSsz : VS.size = prog.surfaces.size := by simp [VS, pushN_size]
  have hVSat : ∀ i, i < prog.surfaces.size → VS[i]! = vsElem prog bs L (nSec0 prog) i :=
    fun i hi => pushN_get0 _ _ i hi
  have hOrd : ∀ i, i < prog.surfaces.size → L.surfOrdinals[i]! = nSec0 prog + i + 1 := by
    intro i hi
    rw [(L.hSurfVmBase i hi).2]
    unfold nSec0
    cases prog.scratch.isSome <;> cases prog.kernel.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨info, hT, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ :=
    tailG_ok prog bs L sF.allSections (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0))
      (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) (kernSecOpt prog bs L) (scratchSecOf prog bs L)
      L.scratchVmSize? VS prog.ident prog.noteVersion rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hk1 hk2 hk3 hs1 hs2 hs3 hs4
      (by rw [e1, pushN_size, k1])
      (fun i hi => by
        rw [hOrd i hi, e1, show nSec0 prog + i + 1 - 1 = (asK (BR := BR) (TD := TD) (SS := SS) prog bs L).allSections.size + i
          by rw [k1]; rfl, pushN_get_new _ _ _ i hi]
        exact ⟨rfl, rfl⟩)
      hVSsz
      (fun i hi => by rw [hVSat i hi, hOrd i hi]; exact ⟨rfl, rfl, rfl⟩)
      (by
        apply Array.ext
        · simp [hVSsz, L.hArrSz.2.2.2.1]
        · intro i h1 _
          simp only [Array.getElem_map]
          have hi : i < prog.surfaces.size := by simp at h1; omega
          rw [← getElem!_pos VS i (by rw [hVSsz]; exact hi), hVSat i hi,
            ← getElem!_pos L.surfVmAddrs i (by rw [L.hArrSz.2.2.2.1]; exact hi)]
          rfl)
      (by rw [L.hTotalSurfVm]; exact pushN_foldl_vm _ _)
  refine ⟨info, ?_, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
  rw [e9, e10, e11, l5, l6, l7]
  exact hT

end Glue

end Vane.Proofs.HwxRoundTrip
