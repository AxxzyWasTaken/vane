module

public import Vane.Matmul
public import Vane.Conv
import all Vane.Conv
import Vane.Proofs.Alloc
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Alloc
open Vane.Tiling
open Vane.Verify
open Vane.View
open Vane.Matmul
open Vane.Conv

-- ============================================================================
-- 20. Compiler Tiling / Plan Legality Bridge (Vane.Matmul, Vane.Tiling, Vane.Conv)
-- ============================================================================

private theorem nat_range_of_or_false {x hi : Nat} (h : (x == 0 || decide (x > hi)) = false) :
    1 ≤ x ∧ x ≤ hi := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h
  exact ⟨Nat.pos_of_ne_zero h.1, Nat.le_of_not_lt h.2⟩

private theorem findFirstSome_eq_some {α β : Type} {xs : List α} {f : α → Option β} {y : β}
    (h : findFirstSome xs f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    unfold findFirstSome at h
    cases hhd : f hd with
    | some z =>
      rw [hhd] at h
      exact ⟨hd, List.mem_cons_self, Option.some.inj h ▸ hhd⟩
    | none =>
      rw [hhd] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem mem_natRange_iff (lo hi x : Nat) :
    x ∈ natRange lo hi ↔ lo ≤ x ∧ x < hi := by
  have haux : ∀ d lo, d = hi - lo → (x ∈ natRange lo hi ↔ lo ≤ x ∧ x < hi) := by
    intro d
    induction d with
    | zero =>
      intro lo hd
      have hnot : ¬ lo < hi := Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hd.symm)
      unfold natRange
      simp only [hnot, ↓reduceDIte, List.not_mem_nil, false_iff]
      exact fun ⟨h1, h2⟩ => hnot (Nat.lt_of_le_of_lt h1 h2)
    | succ r ih =>
      intro lo hd
      have hlt : lo < hi := Nat.lt_of_not_le fun hle => Nat.succ_ne_zero r (hd.trans (Nat.sub_eq_zero_of_le hle))
      have hr : r = hi - (lo + 1) := by rw [Nat.sub_add_eq, ← hd]; rfl
      unfold natRange
      simp only [hlt, ↓reduceDIte, List.mem_cons, ih (lo + 1) hr]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.le_refl _, hlt⟩
        · exact ⟨Nat.le_of_succ_le h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨hgt, h2⟩
  exact haux (hi - lo) lo rfl

/-- `ceilLog2 m` covers `m` (`m ≤ 2 ^ ceilLog2 m`) for all `m ≥ 1`, and `ceilLog2 m ≤ 4` for `m ≤ 16`. -/
theorem ceilLog2_spec (m : Nat) :
    (1 ≤ m → m ≤ 2 ^ ceilLog2 m) ∧ (m ≤ 16 → ceilLog2 m ≤ 4) := by
  constructor
  · intro hm
    unfold ceilLog2
    split
    · rename_i hle; exact hle
    · rename_i hgt
      have hpos : m - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_le hgt))
      exact Nat.sub_add_cancel hm ▸ (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
  · intro hm16
    unfold ceilLog2
    split
    · exact Nat.zero_le 4
    · rename_i hgt
      have h1lt : 1 < m := Nat.lt_of_not_le hgt
      have hpos : m - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt h1lt)
      exact (Nat.log2_lt hpos).mpr
        (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one h1lt) Nat.zero_lt_one) hm16)

/-- `matmulChunkSize k` is always 64-byte aligned and covers `2 * k` fp16 bytes. -/
theorem matmulChunkSize_aligned (k : Nat) :
    matmulChunkSize k % 64 = 0 ∧ 2 * k ≤ matmulChunkSize k :=
  ⟨alignUp_dvd_64 (2 * k), alignUp_ge (2 * k) 64⟩

/-- Any `MatmulSpec` accepted by `validateMatmulSpec` satisfies all dimension and 64 KiB chunk bounds. -/
theorem validateMatmulSpec_bounds (spec : MatmulSpec)
    (h : validateMatmulSpec spec = .ok ()) :
    1 ≤ spec.b ∧ spec.b ≤ 65535 ∧
    1 ≤ spec.m ∧ spec.m ≤ 2048 ∧
    1 ≤ spec.k ∧ spec.k ≤ 65535 ∧
    1 ≤ spec.n ∧ spec.n ≤ 65535 ∧
    matmulChunkSize spec.k ≤ maxKernelChunkBytes := by
  unfold validateMatmulSpec at h
  have ⟨hb, hm, hk, h⟩ := ProofHelpers.except_ite_throw_3 h
  have ⟨hn, _, h⟩ := ProofHelpers.except_ite_throw_2 h
  obtain ⟨hcs, _⟩ := except_if_do_throw_ok h
  have ⟨hb1, hb2⟩ := nat_range_of_or_false hb
  have ⟨hm1, hm2⟩ := nat_range_of_or_false hm
  have ⟨hk1, hk2⟩ := nat_range_of_or_false hk
  have ⟨hn1, hn2⟩ := nat_range_of_or_false hn
  exact ⟨hb1, hb2, hm1, hm2, hk1, hk2, hn1, hn2, Nat.le_of_not_lt hcs⟩

/-- Any scratch transpose planned by `planMatmulScratchTranspose` has a 64-byte-aligned scratch
    allocation covering the full `[B, cols, 1, rows]` fp16 output tensor span. -/
theorem planMatmulScratchTranspose_aligned_and_covers
    (b rows cols : Nat) (cp : ViewCopy) (reqScratch : Nat)
    (h : planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)) :
    reqScratch % 64 = 0 ∧ b * cols * alignUp (2 * rows) 64 ≤ reqScratch := by
  unfold planMatmulScratchTranspose at h
  obtain ⟨_, h1⟩ := except_if_do_throw_ok h
  split at h1
  · rename_i h11
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    rcases h11 with ⟨rfl, rfl⟩
    injection h1 with hpair
    injection hpair with _ hreq
    rw [← hreq]
    exact ⟨alignUp_dvd_64 _, by
      change b * 1 * 64 ≤ alignUp (b * 64) 64
      rw [Nat.mul_one]
      exact alignUp_ge (b * 64) 64⟩
  · obtain ⟨_, h2⟩ := except_if_do_throw_ok h1
    injection h2 with hpair
    injection hpair with _ hreq
    rw [← hreq]
    exact ⟨alignUp_dvd_64 _, Nat.le_trans (Nat.le_max_left _ _) (alignUp_ge _ 64)⟩

private theorem maxEndOf_le (rs : List Range) (cap : Nat) (h : ∀ r ∈ rs, r.hi ≤ cap) :
    maxEndOf rs ≤ cap := by
  unfold maxEndOf
  have haux : ∀ acc, acc ≤ cap → rs.foldl (fun a r => max a r.hi) acc ≤ cap := by
    induction rs with
    | nil => exact fun _ ha => ha
    | cons r rest ih =>
      intro acc ha
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (max acc r.hi)
        (Nat.max_le.mpr ⟨ha, h r List.mem_cons_self⟩)
  exact haux 0 (Nat.zero_le cap)

private theorem except_if_err_4 {α : Type} {c1 c2 c3 c4 : Prop}
    [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    {e1 e2 e3 e4 : String} {k : Except String α} {v : α}
    (h : (if c1 then Except.error e1 else if c2 then Except.error e2 else
          if c3 then Except.error e3 else if c4 then Except.error e4 else k) = .ok v) :
    ¬ c1 ∧ ¬ c2 ∧ ¬ c3 ∧ ¬ c4 ∧ k = .ok v := by
  obtain ⟨h1, h⟩ := except_if_err_ok h
  obtain ⟨h2, h⟩ := except_if_err_ok h
  obtain ⟨h3, h⟩ := except_if_err_ok h
  obtain ⟨h4, h⟩ := except_if_err_ok h
  exact ⟨h1, h2, h3, h4, h⟩

private theorem validateConvShape_cout_vy (sh : ConvSpec) (h : validateConvShape sh = .ok ()) :
    1 ≤ sh.cout ∧ 1 ≤ sh.vy := by
  unfold validateConvShape at h
  have ⟨_, _, _, h⟩ := ProofHelpers.except_ite_throw_3 h
  have ⟨_, hcout, _, h⟩ := ProofHelpers.except_ite_throw_3 h
  have ⟨hhv, _⟩ := ProofHelpers.except_ite_throw_ok h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hhv
  refine ⟨(nat_range_of_or_false hcout).1, ?_⟩
  rcases hhv.2 with h1 | h1 <;> rw [h1] <;> exact Nat.le_of_ble_eq_true rfl

private theorem findFreeOffset_add_le {occ : List Range} {sz off : Nat}
    (hf : findFreeOffset occ (alignUp sz Vane.Program.dmaLineBytes) l2CapacityBytes = some off) :
    off + sz ≤ l2CapacityBytes :=
  Nat.le_trans (Nat.add_le_add_left (alignUp_ge sz _) off) (findFreeOffset_sound _ _ _ _ hf).1

private theorem matmul_placed_peak_le (srcIsL2 resIsL2 : Bool) (occupied : List Range)
    (srcSz resSz sb rb pk : Nat) (hocc : ∀ r ∈ occupied, r.hi ≤ l2CapacityBytes)
    (hpl : (if srcIsL2 && resIsL2 then some (0, 0, maxEndOf occupied)
            else if !srcIsL2 && resIsL2 then
              (findFreeOffset occupied (alignUp srcSz Vane.Program.dmaLineBytes) l2CapacityBytes).map fun sb =>
                (sb, 0, max (maxEndOf occupied) (sb + srcSz))
            else if srcIsL2 && !resIsL2 then
              (findFreeOffset occupied (alignUp resSz Vane.Program.dmaLineBytes) l2CapacityBytes).map fun rb =>
                (0, rb, max (maxEndOf occupied) (rb + resSz))
            else match findFreeOffset occupied (alignUp srcSz Vane.Program.dmaLineBytes) l2CapacityBytes with
              | none => none
              | some sb =>
                match findFreeOffset ({ base := sb, bytes := alignUp srcSz Vane.Program.dmaLineBytes } :: occupied)
                    (alignUp resSz Vane.Program.dmaLineBytes) l2CapacityBytes with
                | none => none
                | some rb => some (sb, rb, max (maxEndOf occupied) (max (sb + srcSz) (rb + resSz)))) = some (sb, rb, pk)) :
    pk ≤ l2CapacityBytes := by
  have hmaxOcc := maxEndOf_le occupied l2CapacityBytes hocc
  cases srcIsL2 <;> cases resIsL2 <;> simp only [Bool.and_true, Bool.and_false, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hpl
  · cases hf1 : findFreeOffset occupied (alignUp srcSz Vane.Program.dmaLineBytes) l2CapacityBytes with
    | none => simp [hf1] at hpl
    | some sb' =>
      simp only [hf1] at hpl
      cases hf2 : findFreeOffset ({ base := sb', bytes := alignUp srcSz Vane.Program.dmaLineBytes } :: occupied)
          (alignUp resSz Vane.Program.dmaLineBytes) l2CapacityBytes with
      | none => simp [hf2] at hpl
      | some rb' =>
        simp only [hf2, Option.some.injEq, Prod.mk.injEq] at hpl
        rcases hpl with ⟨rfl, rfl, rfl⟩
        exact Nat.max_le.mpr ⟨hmaxOcc, Nat.max_le.mpr ⟨findFreeOffset_add_le hf1, findFreeOffset_add_le hf2⟩⟩
  · obtain ⟨_, hf1, hpl⟩ := Option.map_eq_some_iff.mp hpl
    exact (Prod.mk.injEq .. |>.mp (Prod.mk.injEq .. |>.mp hpl).2).2 ▸
      Nat.max_le.mpr ⟨hmaxOcc, findFreeOffset_add_le hf1⟩
  · obtain ⟨_, hf1, hpl⟩ := Option.map_eq_some_iff.mp hpl
    exact (Prod.mk.injEq .. |>.mp (Prod.mk.injEq .. |>.mp hpl).2).2 ▸
      Nat.max_le.mpr ⟨hmaxOcc, findFreeOffset_add_le hf1⟩
  · rcases Prod.mk.injEq .. |>.mp (Option.some.inj hpl) with ⟨_, hpl⟩
    exact (Prod.mk.injEq .. |>.mp hpl).2 ▸ hmaxOcc

/-- Direct legality bridge for production `chooseMatmulTaskPlan`: whenever it returns `.ok plan`,
    the plan satisfies every structural, bitfield, coverage, strip-width, and 2 MiB L2 capacity
    bound enforced by `Vane/Verify.lean`. -/
theorem chooseMatmulTaskPlan_legal
    (target : Target) (m k n : Nat) (srcIsL2 resIsL2 : Bool)
    (occupied : List Range) (plan : MatmulTaskPlan)
    (hok : chooseMatmulTaskPlan target m k n srcIsL2 resIsL2 occupied = .ok plan) :
    1 ≤ m ∧ m ≤ 16 ∧
    1 ≤ k ∧ 1 ≤ n ∧ n ≤ 65535 ∧
    plan.tiling.f = ceilLog2 m ∧
    plan.tiling.logNE = plan.tiling.f ∧
    plan.tiling.f ≤ 4 ∧
    m ≤ 2 ^ plan.tiling.f ∧
    plan.tiling.fat = 0 ∧
    plan.tiling.ocg = 0 ∧
    plan.tiling.tileHeight = 1 ∧
    plan.tiling.shPref ≤ plan.tiling.shMax ∧
    plan.tiling.shMax ≤ 4 ∧
    8 ≤ stripWidth plan.tiling ∧ stripWidth plan.tiling ≤ 256 ∧
    ((∀ r ∈ occupied, r.hi ≤ l2CapacityBytes) → plan.l2TaskPeak ≤ l2CapacityBytes) := by
  unfold chooseMatmulTaskPlan at hok
  obtain ⟨hdims, hok⟩ := except_if_err_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdims
  rcases hdims with ⟨⟨⟨⟨hm0, hm16⟩, hk0⟩, hn0⟩, hn65⟩
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hm16' : m ≤ 16 := Nat.le_of_not_lt hm16
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn65' : n ≤ 65535 := Nat.le_of_not_lt hn65
  dsimp only at hok
  split at hok
  · rename_i p hch
    injection hok with hok; subst hok
    obtain ⟨wantDirect, _, h1⟩ := findFirstSome_eq_some hch
    obtain ⟨shPref, _, h2⟩ := findFirstSome_eq_some h1
    obtain ⟨hstrip, h2⟩ := ProofHelpers.option_ite_some_none h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstrip
    by_cases hstart : max shPref (coverMin n ((128 : Nat) >>> shPref) 0) ≤ 4
    · rw [ite_eq_left hstart] at h2
      obtain ⟨shMax, hshMaxMem, hcand⟩ := findFirstSome_eq_some h2
      rw [mem_natRange_iff] at hshMaxMem
      unfold tryMatmulPlanCandidate at hcand
      obtain ⟨_, hcand⟩ := ProofHelpers.option_ite_some_none hcand
      obtain ⟨⟨sb, rb, pk⟩, hpl, hpEq⟩ := Option.map_eq_some_iff.mp hcand
      subst hpEq
      have hcl := ceilLog2_spec m
      exact ⟨hm1, hm16', hk1, hn1, hn65', rfl, rfl, hcl.2 hm16', hcl.1 hm1, rfl, rfl, rfl,
        Nat.le_trans (Nat.le_max_left _ _) hshMaxMem.1, Nat.le_of_lt_succ hshMaxMem.2,
        hstrip.1, hstrip.2, fun hocc => matmul_placed_peak_le srcIsL2 resIsL2 occupied _ _ sb rb pk hocc hpl⟩
    · rw [ite_eq_right hstart] at h2; cases h2
  · cases hok

/-- Full legality bounds extracted from `validateConvTiling`: covers `logNE`, `fat`, `f`, `wu`,
    `ocg`, `cout` coverage, `stripWidth`, `shPref`, `shMax`, `tileHeight`, 64-byte L2 alignment,
    and the 2 MiB L2 SRAM capacity cap. -/
theorem validateConvTiling_full_bounds
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : validateConvTiling target sh t extraChunkBytes hasBiasInKernel = .ok ()) :
    t.logNE ≤ 4 ∧
    t.fat ≤ 1 ∧
    t.f + t.fat ≤ t.logNE ∧
    t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    (sh.effMode = .dense → sh.is1x1 = true → sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    resBaseBytesConv sh t % 64 = 0 ∧
    l2UseBytesConv target sh t ≤ l2CapacityBytes := by
  unfold validateConvTiling at h
  obtain ⟨⟨⟩, hsaf, hpol⟩ := except_bind_ok h
  unfold validateConvSafety at hsaf
  obtain ⟨⟨⟩, hshOk, hsaf⟩ := except_bind_ok hsaf
  have hvyPos : 1 ≤ sh.vy := (validateConvShape_cout_vy sh hshOk).2
  obtain ⟨hLogNE, hFat, hFfat, hWu, hsaf⟩ := except_if_err_4 hsaf
  obtain ⟨⟨⟩, hocg, hsaf⟩ := except_bind_ok hsaf
  obtain ⟨⟨⟩, hcov, hsaf⟩ := except_bind_ok hsaf
  obtain ⟨hstrip, hSh, hShMax, hTh, hsaf⟩ := except_if_err_4 hsaf
  obtain ⟨hL2, _⟩ := except_if_err_ok hsaf
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hstrip
  unfold validateConvChooserPolicy at hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨hthHo, _⟩ := except_if_do_throw_ok hpol
  have hThOutH : t.tileHeight ≤ sh.outH :=
    Nat.le_trans (Nat.le_of_not_lt hthHo) (Nat.le_mul_of_pos_right _ hvyPos)
  have hocgDw : sh.effMode = .depthwise → t.ocg = 0 := by
    intro hdw
    unfold validateConvOcgSafety at hocg
    rw [hdw] at hocg
    obtain ⟨h0, _⟩ := except_if_err_ok hocg
    simpa using h0
  have hocgDense : sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4) := by
    intro hd
    unfold validateConvOcgSafety at hocg
    rw [hd] at hocg
    obtain ⟨hle, _⟩ := except_if_err_ok hocg
    exact Nat.le_of_not_lt hle
  have hcov1x1 : sh.effMode = .dense → sh.is1x1 = true →
      sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg := by
    intro hd hk1
    unfold validateConvCoverageSafety at hcov
    rw [hd] at hcov
    rw [ite_eq_left hk1] at hcov
    obtain ⟨hle, _⟩ := except_if_err_ok hcov
    exact Nat.le_of_not_lt hle
  exact ⟨Nat.le_of_not_lt hLogNE, Nat.le_of_not_lt hFat, Nat.le_of_not_lt hFfat, Nat.le_of_not_lt hWu,
    hocgDw, hocgDense, hcov1x1,
    Nat.le_of_not_lt hstrip.1, Nat.le_of_not_lt hstrip.2,
    Nat.le_of_not_lt hSh, Nat.le_of_not_lt hShMax,
    Nat.pos_of_ne_zero (fun h0 => hTh (by rw [h0]; rfl)), hThOutH,
    alignUp_dvd_64 _, Nat.le_of_not_lt hL2⟩

/-- Any tiling returned by production `chooseConvTiling` passes `validateConvTiling`. -/
theorem chooseConvTiling_valid
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : chooseConvTiling target sh extraChunkBytes hasBiasInKernel = .ok t) :
    validateConvTiling target sh t extraChunkBytes hasBiasInKernel = .ok () := by
  unfold chooseConvTiling at h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · rename_i cand hch
    injection h with h; subst h
    obtain ⟨_, _, h1⟩ := findFirstSome_eq_some hch
    obtain ⟨_, _, h2⟩ := findFirstSome_eq_some h1
    obtain ⟨_, _, h3⟩ := findFirstSome_eq_some h2
    obtain ⟨_, h3⟩ := ProofHelpers.option_ite_some_none h3
    split at h3
    · cases h3
    · obtain ⟨_, _, h4⟩ := findFirstSome_eq_some h3
      obtain ⟨_, h4⟩ := ProofHelpers.option_ite_some_none h4
      split at h4
      · obtain ⟨_, _, h5⟩ := findFirstSome_eq_some h4
        split at h5
        · split at h5
          · rename_i hv; injection h5 with h5; subst h5; exact hv
          · cases h5
        · cases h5
      · cases h4
  · cases h

/-- Direct legality bridge for production `chooseConvTiling`: every `.ok t` satisfies all hardware
    safety bounds, `ocg` & channel-coverage bounds, strip width, alignment, and the 2 MiB L2 cap. -/
theorem chooseConvTiling_legal
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : chooseConvTiling target sh extraChunkBytes hasBiasInKernel = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    (sh.effMode = .dense → sh.is1x1 = true → sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    resBaseBytesConv sh t % 64 = 0 ∧
    l2UseBytesConv target sh t ≤ l2CapacityBytes :=
  validateConvTiling_full_bounds target sh t extraChunkBytes hasBiasInKernel
    (chooseConvTiling_valid target sh t extraChunkBytes hasBiasInKernel h)

/-- Direct legality bridge for 1x1 conv tiling (`chooseTiling`): every `.ok t` satisfies
    `ocg ≤ 4`, `Cout ≤ 2^(f + ocg + bonus)`, alignment, and `l2UseBytes ≤ 2 MiB`. -/
theorem chooseTiling_conv1x1_legal
    (target : Target) (sh : Conv1x1Shape) (t : Tiling)
    (h : chooseTiling target sh = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    t.ocg ≤ 4 ∧
    sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.h ∧
    l2UseBytes target sh t ≤ l2CapacityBytes := by
  obtain ⟨h1, h2, h3, h4, _, hocg, hcov, hsw1, hsw2, hsp, hsm, hth1, hth2, _, hl2⟩ :=
    chooseConvTiling_legal target sh.toConvSpec t 0 false h
  have houtH : sh.toConvSpec.outH = sh.h := Nat.mul_one sh.h
  exact ⟨h1, h2, h3, h4, hocg rfl, hcov rfl rfl, hsw1, hsw2, hsp, hsm, hth1, houtH ▸ hth2, hl2⟩

/-- Direct legality bridge for 3x3 conv tiling (`chooseConv3x3Tiling`): every `.ok t` satisfies
    `ocg` bounds, strip width, tile height, and `l2UseBytes3x3 ≤ 2 MiB`. -/
theorem chooseConv3x3Tiling_legal
    (target : Target) (sh : Conv3x3Shape) (t : Tiling)
    (h : chooseConv3x3Tiling target sh = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if sh.stride == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    l2UseBytes3x3 target sh t ≤ l2CapacityBytes := by
  obtain ⟨h1, h2, h3, h4, hdw, hdn, _, hsw1, hsw2, hsp, hsm, hth1, hth2, _, hl2⟩ :=
    chooseConvTiling_legal target sh.toConvSpec t 0 false h
  have hocg : sh.effMode = .dense →
      t.ocg ≤ (if sh.stride == 1 then target.profile.dense3x3Stride1MaxOcg else 4) := fun hd => by
    simpa [Conv3x3Shape.toConvSpec, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sx, ConvSpec.sy]
      using hdn hd
  exact ⟨h1, h2, h3, h4, hdw, hocg, hsw1, hsw2, hsp, hsm, hth1, hth2, hl2⟩

private theorem foldl_add_replicate (n s init : Nat) :
    (Array.replicate n s).foldl (· + ·) init = init + n * s := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    have hpush : Array.replicate (k + 1) s = (Array.replicate k s).push s := by
      apply Array.ext'; simp [List.replicate_succ']
    rw [hpush, Array.foldl_push, ih, Nat.succ_mul, Nat.add_assoc]

private theorem ceilDiv_eq_div_add_ite {a b : Nat} (hb : 0 < b) :
    ceilDiv a b = a / b + (if a % b = 0 then 0 else 1) := by
  unfold ceilDiv
  rw [beq_false_of_ne (Nat.ne_of_gt hb)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hr0 : a % b = 0
  · simp only [hr0, ↓reduceIte, Nat.add_zero]
    have hdiv : (a / b) * b = a := by
      have h := Nat.div_add_mod a b; rw [hr0, Nat.add_zero, Nat.mul_comm] at h; exact h
    conv => lhs; rw [← hdiv, Nat.add_sub_assoc hb, ProofHelpers.mul_add_div (Nat.sub_lt hb Nat.zero_lt_one)]
  · simp only [hr0, ↓reduceIte]
    have hrPos : 1 ≤ a % b := Nat.pos_of_ne_zero hr0
    have hrLt : a % b < b := Nat.mod_lt a hb
    have h1 : a + b - 1 = (a / b + 1) * b + (a % b - 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, ← Nat.add_sub_assoc hrPos,
        Nat.add_comm b (a % b), ← Nat.add_sub_assoc (Nat.le_trans hrPos (Nat.le_add_right _ _)),
        ← Nat.add_assoc, Nat.mul_comm (a / b) b, Nat.div_add_mod]
    rw [h1, ProofHelpers.mul_add_div (Nat.lt_trans (Nat.sub_lt hrPos Nat.zero_lt_one) hrLt)]

private theorem trySliceWidth_sound (canFit : Nat → Bool) (cout s : Nat) (slices : Array Nat)
    (htry : (if s == 0 || s >= cout then none
             else if ceilDiv cout s > 255 then none
             else if canFit s && (cout % s == 0 || canFit (cout % s)) then
               some (if cout % s == 0 then Array.replicate (cout / s) s else (Array.replicate (cout / s) s).push (cout % s))
             else none) = some slices) :
    1 ≤ slices.size ∧ slices.size ≤ 255 ∧
    slices.foldl (· + ·) 0 = cout ∧
    ∀ x ∈ slices.toList, 1 ≤ x ∧ x ≤ cout ∧ canFit x = true := by
  obtain ⟨hsBounds, htry⟩ := ProofHelpers.option_ite_none_some htry
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hsBounds
  have hsPos : 1 ≤ s := Nat.pos_of_ne_zero hsBounds.1
  have hsLe : s ≤ cout := Nat.le_of_lt (Nat.lt_of_not_ge hsBounds.2)
  by_cases h255Gt : ceilDiv cout s > 255
  · rw [ite_eq_left h255Gt] at htry; cases htry
  · rw [ite_eq_right h255Gt] at htry
    obtain ⟨hcan, htry⟩ := ProofHelpers.option_ite_some_none htry
    injection htry with htry; subst htry
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcan
    rcases hcan with ⟨hfitS, hremCase⟩
    have h255 : ceilDiv cout s ≤ 255 := Nat.le_of_not_lt h255Gt
    have hceilEq := ceilDiv_eq_div_add_ite (a := cout) hsPos
    have hqPos : 1 ≤ cout / s := Nat.div_pos hsLe hsPos
    by_cases hr0 : cout % s = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hr0)]; rw [ite_eq_left hr0, Nat.add_zero] at hceilEq
      refine ⟨(Array.size_replicate ..).symm ▸ hqPos,
        (Array.size_replicate ..).symm ▸ hceilEq ▸ h255, ?_, fun x hx => ?_⟩
      · rw [foldl_add_replicate, Nat.zero_add, Nat.mul_comm]
        have hdm := Nat.div_add_mod cout s; rwa [hr0, Nat.add_zero] at hdm
      · rw [Array.toList_replicate, List.mem_replicate] at hx
        exact hx.2 ▸ ⟨hsPos, hsLe, hfitS⟩
    · rw [ite_eq_right (by rw [beq_false_of_ne hr0]; exact Bool.false_ne_true)]
      rw [ite_eq_right hr0] at hceilEq
      have hsz : ((Array.replicate (cout / s) s).push (cout % s)).size = cout / s + 1 := by
        rw [Array.size_push, Array.size_replicate]
      refine ⟨hsz ▸ Nat.succ_pos _, hsz ▸ hceilEq ▸ h255, ?_, fun x hx => ?_⟩
      · rw [Array.foldl_push, foldl_add_replicate, Nat.zero_add, Nat.mul_comm, Nat.div_add_mod]
      · rw [Array.toList_push, Array.toList_replicate, List.mem_append,
          List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl
        · exact ⟨hsPos, hsLe, hfitS⟩
        · exact ⟨Nat.pos_of_ne_zero hr0, Nat.mod_le cout s, hremCase.resolve_left hr0⟩

/-- Soundness & output-channel conservation for production `chooseConv1x1OutputSlices`:
    whenever `.ok slices` is returned, `1 ≤ slices.size ≤ 255`, the slice widths sum to exact
    `cout`, and every slice width `s ∈ slices` admits a legal single-task `chooseConvTiling`. -/
theorem chooseConv1x1OutputSlices_sound
    (target : Target) (h w cin cout : Nat)
    (extraChunkBytes : Nat := 0) (hasBias : Bool := false)
    (slices : Array Nat)
    (hok : chooseConv1x1OutputSlices target h w cin cout extraChunkBytes hasBias = .ok slices) :
    1 ≤ slices.size ∧ slices.size ≤ 255 ∧
    slices.foldl (· + ·) 0 = cout ∧
    ∀ s ∈ slices.toList,
      1 ≤ s ∧ s ≤ cout ∧
      (chooseConvTiling target { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := s }
        extraChunkBytes (hasBias && s > 1)).isOk = true := by
  unfold chooseConv1x1OutputSlices at hok
  obtain ⟨⟨⟩, hsh, hok⟩ := except_bind_ok hok
  have hcoutPos : 1 ≤ cout := (validateConvShape_cout_vy _ hsh).1
  let canFit : Nat → Bool := fun dc =>
    (chooseConvTiling target { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := dc }
      extraChunkBytes (hasBias && dc > 1)).isOk
  cases hfit : canFit cout with
  | true =>
    change (if canFit cout = true then _ else _) = Except.ok slices at hok
    rw [ite_eq_left hfit] at hok
    injection hok with hok; subst hok
    refine ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl, Nat.zero_add cout, fun s hs => ?_⟩
    rw [List.mem_singleton.mp hs]
    exact ⟨hcoutPos, Nat.le_refl _, hfit⟩
  | false =>
    change (if canFit cout = true then _ else _) = Except.ok slices at hok
    rw [ite_eq_right (by rw [hfit]; exact Bool.false_ne_true)] at hok
    obtain ⟨_, hok⟩ := except_if_do_throw_ok hok
    dsimp only at hok
    split at hok
    · rename_i sl hch
      injection hok with hok; subst hok
      obtain ⟨_, _, h1⟩ := findFirstSome_eq_some hch
      obtain ⟨_, _, htry⟩ := findFirstSome_eq_some h1
      exact trySliceWidth_sound canFit cout _ sl htry
    · cases hok

end Vane.Proofs
