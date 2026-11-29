import Vane.Proofs.Core.VerifyStages
import Vane.Proofs.Core.VerifyEval
import Vane.Proofs.Core.PeEmit

/-!
# The verifier accepts every PE task

`verifyPeTaskMulti_pe`: `Vane.Verify.verifyPeTaskMulti` accepts the single decoded task of a
program emitted for any `PeOp` (`PeProgramEmitted`): `abs`, `square`, a chain, a binary op with or
without `rev`; for every legal tiling, direct or staged, on both targets.

The proof evaluates the verifier in program order (`VerifyEval`), once, for a task of geometry
`g` (`verifyPeTaskMulti_geom`). Everything it is evaluated from is established once, for every
geometry:

* the register lookups of the task (`regs_of_keys` on the key list of P1);
* the L2 layout as the verifier recomputes it (`peL2_fields`) and its accesses
  (`vCheckTaskL2Accesses_pe`);
* a DMA port on a surface (`peDmaPort_ok`), used for source 1, for source 2 and for the result;
* the broadcast flags of a two-source task (`peBcast_ok`);
* the arithmetic block (`peOp_arith`), the only place the op enters: either a legal `peOp` word
  (`abs`, `square`, the five binary ops) or the constants of a chain.

A one-source and a two-source task run through the same evaluation: the facts about source 2
are stated for `g.src2` and are empty for a one-source task. Direct and staged tilings differ
only in whether the staged block is looked up; `rev` only swaps which surface is source 1, which
`PeGeomSurfaces` hides.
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

/-- The verifier's test for a source staged whole is `peL2Whole`. -/
theorem peL2Whole_fold (o s : TensorDims) (th : Nat) :
    (s.c == 1 && s.h == 1 && decide (s.w > 1) && decide (o.h > 1) && decide (th < o.h)) = peL2Whole o s th := rfl

/-- The fields of the L2 layout of a task in terms of each other, in the form the verifier
    recomputes them: source 1, source 2 when there is one, and the result. A source row is at or
    above the 64-byte DMA line floor. -/
theorem peL2_fields (target : Target) (g : PeGeom) (t : PeTiling) :
    2 * (if (g.twoSrc && peL2Whole g.out g.src1 t.tileHeight) = true then alignUp g.src1.w 8
      else min (alignUp g.src1.w 8) (max (1 <<< t.k) 32)) = (g.l2 target t).row1 ∧
    ¬ (g.l2 target t).row1 < 2 * min (alignUp g.src1.w 8) (max (1 <<< t.k) 32) ∧
    g.src1.c * (g.l2 target t).row1 = (g.l2 target t).u1 ∧
    (if g.src1.h > 1 then t.tileHeight else 1) * (g.l2 target t).u1 = (g.l2 target t).size1 ∧
    (∀ s2 ∈ g.src2Dims,
      2 * (if peL2Whole g.out s2 t.tileHeight = true then alignUp s2.w 8
        else min (alignUp s2.w 8) (max (1 <<< t.k) 32)) = (g.l2 target t).row2 ∧
      ¬ (g.l2 target t).row2 < 2 * min (alignUp s2.w 8) (max (1 <<< t.k) 32) ∧
      s2.c * (g.l2 target t).row2 = (g.l2 target t).u2 ∧
      (if s2.h > 1 then t.tileHeight else 1) * (g.l2 target t).u2 = (g.l2 target t).size2) ∧
    2 * min (alignUp g.out.w 8) (max (1 <<< t.k) 32) = (g.l2 target t).drow ∧
    g.out.c * (g.l2 target t).drow = (g.l2 target t).du ∧
    vPeIsDirect target g.out.w t.k = (g.l2 target t).direct ∧
    ((g.l2 target t).direct = true →
      vPeDirectResBytes g.out.c (g.l2 target t).drow t.tileHeight = (g.l2 target t).resL2Bytes) ∧
    ((g.l2 target t).direct = false → t.tileHeight * (g.l2 target t).du = (g.l2 target t).resL2Bytes) := by
  have hFloor : ∀ (w M : Nat) (c : Prop) [Decidable c],
      ¬ 2 * (if c then alignUp w 8 else min (alignUp w 8) M) < 2 * min (alignUp w 8) M := by
    intro w M c _
    split <;> omega
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;>
    refine ⟨rfl, hFloor _ _ _, rfl, rfl, ?_, rfl, rfl, rfl, fun h => ?_, fun h => ?_⟩
  all_goals
    first
      | (rintro s ⟨⟩; first | done | exact ⟨rfl, hFloor _ _ _, rfl, rfl⟩)
      | (simp only [PeGeom.l2, computePeL2Layout] at h ⊢; simp only [h, ↓reduceIte]; rfl)
      | (simp only [PeGeom.l2, computePeL2Layout] at h ⊢; simp [h])

/-- In a one-source task the result is staged with the strides of the source. -/
theorem peL2_oneSrc (target : Target) (g : PeGeom) (t : PeTiling) (h2 : g.src2 = none) (hEq : g.out = g.src1) :
    (g.l2 target t).drow = (g.l2 target t).row1 ∧ (g.l2 target t).du = (g.l2 target t).u1 := by
  obtain ⟨o, s1, b1, s2⟩ := g
  obtain rfl : s2 = none := h2
  obtain rfl : o = s1 := hEq
  exact ⟨rfl, rfl⟩

/-- A direct tiling never has a strip narrower than the output with a width that is not a
    multiple of 32 pixels (the `[DL]` rule). -/
theorem vPeIsDirect_dl (target : Target) (w k : Nat) (h : vPeIsDirect target w k = true) :
    (decide (w > 1 <<< k) && ((1 <<< k) % 32 != 0)) = false := by
  rw [vPeIsDirect_def] at h
  cases hc : (decide (w > 1 <<< k) && ((1 <<< k) % 32 != 0))
  · rfl
  · simp [hc] at h

/-- The L2 accesses of a task: the stage of source 1, the stage of source 2 when there is one,
    and the result stage. -/
def peL2Accesses (g : PeGeom) (L : PeL2Layout) : List VerifiedL2Access :=
  [{ lo := 0, hi := L.size1, isWrite := true, role := .src1Stage }] ++
  (if g.twoSrc then [{ lo := L.src2Base, hi := L.src2Base + L.size2, isWrite := true, role := .src2Stage }]
    else []) ++
  [{ lo := L.resBase, hi := L.resBase + L.resL2Bytes, isWrite := true, role := .resStage }]

/-- A channel row of a port of width at least 1 is not empty. -/
theorem peL2Row_pos (w k : Nat) (c : Prop) [Decidable c] (hw : 1 ≤ w) :
    0 < 2 * (if c then alignUp w 8 else min (alignUp w 8) (max (1 <<< k) 32)) := by
  have := Vane.Proofs.alignUp_ge w 8
  split <;> omega

/-- The L2 accesses of a legal tiling are non-empty, aligned, inside the 2 MiB L2 and laid out
    one after the other: the intra-task L2 check accepts them. -/
theorem vCheckTaskL2Accesses_pe (target : Target) (g : PeGeom) (t : PeTiling) (hv : g.Valid target t)
    (msg : String) : vCheckTaskL2Accesses (peL2Accesses g (g.l2 target t)).toArray msg = .ok () := by
  obtain ⟨ho, hs1, hsh, hk4, hk, hth1, hth, hl2⟩ := (validatePeTiling_ok_iff target g.out g.src1 g.src2Dims t).mp hv
  obtain ⟨eRow1, -, eU1, eSz1, eSrc2, eDrow, eDu, -, eResD, eResS⟩ := peL2_fields target g t
  have hBase : (g.l2 target t).l2UseBytes = (g.l2 target t).resBase + (g.l2 target t).resL2Bytes ∧
      (g.l2 target t).resBase = alignUp (if g.twoSrc = true then (g.l2 target t).src2Base + (g.l2 target t).size2
        else (g.l2 target t).size1) dmaLineBytes ∧
      (g.twoSrc = true → (g.l2 target t).src2Base = alignUp (g.l2 target t).size1 dmaLineBytes) := by
    rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;> exact ⟨rfl, rfl, fun h => by first | rfl | cases h⟩
  obtain ⟨eUse, eRb, eB2⟩ := hBase
  change (g.l2 target t).l2UseBytes ≤ l2CapacityBytes at hl2
  unfold DimsInRange at ho hs1
  generalize g.l2 target t = L at *
  have hRow1 : 0 < L.row1 := eRow1 ▸ peL2Row_pos _ _ _ (by omega)
  have hU1 : 0 < L.u1 := eU1 ▸ Nat.mul_pos (by omega) hRow1
  have hSz1 : 0 < L.size1 := eSz1 ▸ Nat.mul_pos (by split <;> omega) hU1
  have hDu : 0 < L.du := eDu ▸ Nat.mul_pos (by omega) (eDrow ▸ by have := Vane.Proofs.alignUp_ge g.out.w 8; omega)
  have hRes : 0 < L.resL2Bytes := by
    cases hd : L.direct
    · exact eResS hd ▸ Nat.mul_pos (by omega) hDu
    · have := Vane.Proofs.alignUp_ge (max 2048 (min (g.out.c * L.drow * t.tileHeight) (4 * L.drow * t.tileHeight))) 64
      rw [← eResD hd, vPeDirectResBytes_def, vDmaLineBytes_def]
      omega
  have hAl : ∀ n, alignUp n dmaLineBytes % 64 = 0 ∧ n ≤ alignUp n dmaLineBytes := fun n =>
    ⟨alignUp_dvd_local n 64 (by decide), Vane.Proofs.alignUp_ge n _⟩
  unfold l2CapacityBytes at hl2
  refine vCheckTaskL2Accesses_ok _ _ ?_ ?_
  all_goals
    rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩
  all_goals
    simp only [PeGeom.twoSrc, PeGeom.src2Dims, Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some,
      Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, forall_const,
      Bool.false_eq_true, ↓reduceIte, PeShapesOk] at eSrc2 eRb eB2 hsh
    simp only [peL2Accesses, PeGeom.twoSrc, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.pairwise_cons, List.Pairwise.nil]
    have h1 := hAl L.size1
  · omega
  · obtain ⟨eRow2, -, eU2, eSz2⟩ := eSrc2
    obtain ⟨hs2, -, -⟩ := hsh
    unfold DimsInRange at hs2
    have hRow2 : 0 < L.row2 := eRow2 ▸ peL2Row_pos _ _ _ (by omega)
    have hSz2 : 0 < L.size2 := eSz2 ▸ Nat.mul_pos (by split <;> omega) (eU2 ▸ Nat.mul_pos (by omega) hRow2)
    have h2 := hAl (L.src2Base + L.size2)
    omega
  · omega
  · have h2 := hAl (L.src2Base + L.size2)
    omega

/-! ## Surfaces and DMA ports -/

/-- The surface a BAR slot resolves to (the default surface when it resolves to none). -/
def barSurface (info : HwxInfo) (slot : UInt8) : ValidatedSurface :=
  match resolveBarTarget info slot with
  | .ok (.surface s) => s
  | _ => default

/-- BAR slot `slot` resolves to a surface with the `makeFp16Surface` layout of `d` and direction
    `dir`. -/
def PeSurfAt (info : HwxInfo) (slot : UInt8) (d : TensorDims) (dir : SurfaceDirection) : Prop :=
  resolveBarTarget info slot = .ok (.surface (barSurface info slot)) ∧
    ∃ name, PeSurface d name dir (barSurface info slot)

theorem peSurfAt_intro {info : HwxInfo} {slot : UInt8} {d : TensorDims} {name : String} {dir : SurfaceDirection}
    {s : ValidatedSurface} (hT : resolveBarTarget info slot = .ok (.surface s)) (hS : PeSurface d name dir s) :
    PeSurfAt info slot d dir := by
  have hE : barSurface info slot = s := by simp [barSurface, hT]
  exact ⟨hE.symm ▸ hT, name, hE.symm ▸ hS⟩

/-- The surfaces a task of geometry `g` reads and writes, as its BAR slots resolve in `info`:
    hardware source 1, hardware source 2 when there is one, and the result, the result on a slot
    of its own. Which input surface is source 1 (`rev`) is not visible here. -/
structure PeGeomSurfaces (g : PeGeom) (info : HwxInfo) : Prop where
  src1 : PeSurfAt info g.bar1 g.src1 .input
  src2 : ∀ p ∈ g.src2, PeSurfAt info p.2 p.1 .input
  out : PeSurfAt info g.resBar g.out .output
  bars : (g.resBar == g.bar1) = false ∧ ∀ p ∈ g.src2, (g.resBar == p.2) = false

/-- The surfaces of a compiled program are those of its task's geometry. -/
theorem PeProgramEmitted.geomSurfaces {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling}
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target op d t hwx info text task nWords) : PeGeomSurfaces (peGeom op d) info := by
  by_cases hop : op.isTwoSource = false
  · have hS := h.oneSrc hop
    rw [peGeom_oneSrc d hop]
    exact ⟨peSurfAt_intro hS.bar_input hS.input, fun p hp => (by cases hp), peSurfAt_intro hS.bar_output hS.output,
      ⟨rfl, fun p hp => (by cases hp)⟩⟩
  · obtain ⟨b, xd, zd, rev, rfl⟩ : ∃ b xd zd rev, op = .binary b xd zd rev := by
      cases op <;> first | exact absurd rfl hop | exact ⟨_, _, _, _, rfl⟩
    have hS := h.twoSrc
    cases rev
    · exact ⟨peSurfAt_intro hS.bar_x hS.x, fun p hp => (by cases hp; exact peSurfAt_intro hS.bar_z hS.z),
        peSurfAt_intro hS.bar_output hS.output, ⟨rfl, fun p hp => (by cases hp; rfl)⟩⟩
    · exact ⟨peSurfAt_intro hS.bar_z hS.z, fun p hp => (by cases hp; exact peSurfAt_intro hS.bar_x hS.x),
        peSurfAt_intro hS.bar_output hS.output, ⟨rfl, fun p hp => (by cases hp; rfl)⟩⟩

/-- What the verifier computes for a DMA port (a source or the result) on the surface of BAR
    slot `slot`, read or written whole from offset `0`: the `(BaseLo, BaseHi)` pair resolves to
    that surface, the strides pass with the span of shape `d` as extent, and the surface has
    direction `dir`, one batch and the shape `d`. -/
def PeDmaPortOk (info : HwxInfo) (ws : Array DecodedWrite) (d : TensorDims) (slot : UInt8) (dir : SurfaceDirection)
    (lo hi row plane : Nat) : Prop :=
  (∀ loName hiName msg, vResolveBasePair info ws lo hi loName hiName msg =
    .ok (slot, .surface (barSurface info slot), 0, (regAt ws lo).payloadOffset)) ∧
  (∀ isSurface rowName planeName dirLabel targetLabel msg,
    vVerifyDmaStridesAndBounds ws d.c d.h d.w 0
        (min (barSurface info slot).span.toNat (barSurface info slot).sect.size.toNat) isSurface row plane rowName
        planeName dirLabel targetLabel msg =
      .ok (surfSpan d, classifyStridedWriteCoverage 1 1 d.c d.h d.w 0 0 0 (surfPlane d) (surfRow d))) ∧
  (barSurface info slot).direction = dir ∧ (barSurface info slot).n = 1 ∧
  (barSurface info slot).channels.toNat = d.c ∧ (barSurface info slot).height.toNat = d.h ∧
  (barSurface info slot).width.toNat = d.w

/-- A DMA port whose base pair is zero on the slot of a surface of shape `d`, with the surface
    strides of `d`, is accepted. -/
theorem peDmaPort_ok {info : HwxInfo} {ws : Array DecodedWrite} {d : TensorDims} {slot : UInt8}
    {dir : SurfaceDirection} {lo hi row plane : Nat} (hAt : PeSurfAt info slot d dir)
    (hLo : RegIs ws lo 0 (some slot)) (hHi : RegIs ws hi 0 (some slot))
    (hRow : RegIs ws row (alignUp (2 * d.w) dmaLineBytes).toUInt32 none)
    (hPlane : RegIs ws plane (d.h * alignUp (2 * d.w) dmaLineBytes).toUInt32 none)
    (hd : DimsInRange d) (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat) :
    PeDmaPortOk info ws d slot dir lo hi row plane := by
  obtain ⟨hT, name, hS⟩ := hAt
  obtain ⟨hc, -, hh, -, hw, -⟩ := hd
  have hge := Vane.Proofs.alignUp_ge (2 * d.w) dmaLineBytes
  have hRowLe : alignUp (2 * d.w) dmaLineBytes ≤ d.h * alignUp (2 * d.w) dmaLineBytes := Nat.le_mul_of_pos_left _ hh
  have hR : (regAt ws row).value.toNat = surfRow d := by
    rw [hRow.2.1]; exact u32_toNat_of_le _ (by omega)
  have hP : (regAt ws plane).value.toNat = surfPlane d := by
    rw [hPlane.2.1]; exact u32_toNat_of_le _ hplane
  have hSpan : (d.c - 1) * surfPlane d + d.h * surfRow d = surfSpan d :=
    calc (d.c - 1) * surfPlane d + d.h * surfRow d = (d.c - 1 + 1) * surfPlane d := by
          rw [Nat.add_mul, Nat.one_mul]; rfl
      _ = surfSpan d := by rw [Nat.sub_add_cancel hc]; rfl
  have hCap : surfSpan d ≤ min (barSurface info slot).span.toNat (barSurface info slot).sect.size.toNat := by
    have := hS.span; have := UInt64.le_iff_toNat_le.mp hS.span_le_sect; omega
  refine ⟨fun loName hiName msg => ?_, fun isSurface rowName planeName dirLabel targetLabel msg => ?_, hS.direction,
    hS.n, hS.channels, hS.height, hS.width⟩
  · rw [vResolveBasePair_ok info ws lo hi loName hiName msg hLo.1 hHi.1 hLo.2.2 hHi.2.2 hT, hLo.2.1, hHi.2.1]
    rfl
  · rw [vVerifyDmaStridesAndBounds_ok ws d.c d.h d.w 0 _ isSurface row plane rowName planeName dirLabel
      targetLabel msg hRow.1 hPlane.1 rfl (by rw [hR]; exact hge)
      (by rw [hR]; exact alignUp_dvd_local _ 64 (by decide)) (by rw [hR, hP]; exact Nat.le_refl _) hc hh hw
      (by rw [hR, hP, hSpan]; omega) (by rw [hR, hP]; simp [surfPlane]), hR, hP, hSpan]

/-- A source port of a first task: its DMA port on an input surface, and its dependency word
    (read through DMA, no dependency) with the matching DMA configuration. -/
def PeSrcPortOk (info : HwxInfo) (ws : Array DecodedWrite) (d : TensorDims) (slot : UInt8)
    (lo hi row plane dep cfg : Nat) (depName : String) : Prop :=
  PeDmaPortOk info ws d slot .input lo hi row plane ∧
  ∀ cfgName msg, vDecodeSrcDep info ws dep cfg depName cfgName 0 true msg = .ok (0, 0)

theorem peSrcPort_ok {info : HwxInfo} {ws : Array DecodedWrite} {d : TensorDims} {slot : UInt8}
    {lo hi row plane dep cfg : Nat} {depName : String} (hName : depName = "src1Dep" ∨ depName = "src2Dep")
    (hZero : resolveBarTarget info barSlotConfigZero = .ok .configZero) (hAt : PeSurfAt info slot d .input)
    (hLo : RegIs ws lo 0 (some slot)) (hHi : RegIs ws hi 0 (some slot))
    (hRow : RegIs ws row (alignUp (2 * d.w) dmaLineBytes).toUInt32 none)
    (hPlane : RegIs ws plane (d.h * alignUp (2 * d.w) dmaLineBytes).toUInt32 none)
    (hDep : RegIs ws dep srcDepCodeDma (some 4)) (hCfg : RegIs ws cfg src1DmaCfgValue none)
    (hd : DimsInRange d) (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat) :
    PeSrcPortOk info ws d slot lo hi row plane dep cfg depName :=
  ⟨peDmaPort_ok hAt hLo hHi hRow hPlane hd hplane, fun cfgName msg =>
    vDecodeSrcDep_first info ws dep cfg depName cfgName msg hName hZero hDep.1 hDep.2.2 hDep.2.1 hCfg.1 hCfg.2.1⟩

/-! ## The broadcast flags -/

/-- What the verifier derives from the `peBcast` word of a two-source task with output `o` and
    hardware sources `s1`, `s2`: the six flags, the source shapes they stand for, no flag on an
    axis of size 1, and no axis broadcast by both sources. -/
def PeBcastOk (o s1 s2 : TensorDims) : Prop :=
  (decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src1W" = .ok (peBcastFlag s1.w o.w) ∧
   decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src1H" = .ok (peBcastFlag s1.h o.h) ∧
   decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src1C" = .ok (peBcastFlag s1.c o.c) ∧
   decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src2W" = .ok (peBcastFlag s2.w o.w) ∧
   decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src2H" = .ok (peBcastFlag s2.h o.h) ∧
   decodeFieldChecked peBcastLayout (peBcastWord o s1 s2) "src2C" = .ok (peBcastFlag s2.c o.c)) ∧
  ((if peBcastFlag s1.w o.w = 1 then 1 else o.w) = s1.w ∧
   (if peBcastFlag s1.h o.h = 1 then 1 else o.h) = s1.h ∧
   (if peBcastFlag s1.c o.c = 1 then 1 else o.c) = s1.c ∧
   (if peBcastFlag s2.w o.w = 1 then 1 else o.w) = s2.w ∧
   (if peBcastFlag s2.h o.h = 1 then 1 else o.h) = s2.h ∧
   (if peBcastFlag s2.c o.c = 1 then 1 else o.c) = s2.c) ∧
  ((peBcastFlag s1.w o.w == 1 && o.w == 1) = false ∧ (peBcastFlag s1.h o.h == 1 && o.h == 1) = false ∧
   (peBcastFlag s1.c o.c == 1 && o.c == 1) = false ∧ (peBcastFlag s2.w o.w == 1 && o.w == 1) = false ∧
   (peBcastFlag s2.h o.h == 1 && o.h == 1) = false ∧ (peBcastFlag s2.c o.c == 1 && o.c == 1) = false) ∧
  ((peBcastFlag s1.w o.w == 1 && peBcastFlag s2.w o.w == 1) = false ∧
   (peBcastFlag s1.h o.h == 1 && peBcastFlag s2.h o.h == 1) = false ∧
   (peBcastFlag s1.c o.c == 1 && peBcastFlag s2.c o.c == 1) = false)

/-- One axis of a broadcast: the flags of two compatible sizes against their maximum. -/
theorem peBcastFlag_axis (a b : Nat) (h : a = b ∨ a = 1 ∨ b = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if peBcastFlag a (max a b) = 1 then 1 else max a b) = a ∧
    (if peBcastFlag b (max a b) = 1 then 1 else max a b) = b ∧
    (peBcastFlag a (max a b) == 1 && max a b == 1) = false ∧
    (peBcastFlag b (max a b) == 1 && max a b == 1) = false ∧
    (peBcastFlag a (max a b) == 1 && peBcastFlag b (max a b) == 1) = false := by
  have hI : ∀ x y : Nat, peBcastFlag x y = 1 ↔ x ≠ y := fun x y => by
    unfold peBcastFlag
    by_cases hxy : x = y <;> simp [hxy]
  have hF : ∀ x y : Nat, (peBcastFlag x y == 1) = decide (x ≠ y) := fun x y => by
    unfold peBcastFlag
    by_cases hxy : x = y <;> simp [hxy]
  simp only [hI, hF, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨by split <;> omega, by split <;> omega, by omega, by omega, by omega⟩

theorem peBcast_ok (s1 s2 : TensorDims) (h1 : DimsInRange s1) (h2 : DimsInRange s2) (hc : BcastCompat s1 s2) :
    PeBcastOk (bcastDims s1 s2) s1 s2 := by
  have hEnc := (encodeWord_peBcast _ _ _ _ _ _ (peBcastWord (bcastDims s1 s2) s1 s2)).mpr
    ⟨peBcastFlag_lt s1.w _, peBcastFlag_lt s1.h _, peBcastFlag_lt s1.c _, peBcastFlag_lt s2.w _,
      peBcastFlag_lt s2.h _, peBcastFlag_lt s2.c _, rfl⟩
  have D := fun (f : String) (v : UInt32) hf => Vane.Proofs.encodeWord_decodeFieldChecked _ _ _ f v hEnc hf
  obtain ⟨c1, c2, c3, c4, c5⟩ := peBcastFlag_axis s1.c s2.c hc.1 h1.1 h2.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := peBcastFlag_axis s1.h s2.h hc.2.1 h1.2.2.1 h2.2.2.1
  obtain ⟨w1, w2, w3, w4, w5⟩ := peBcastFlag_axis s1.w s2.w hc.2.2 h1.2.2.2.2.1 h2.2.2.2.2.1
  exact ⟨⟨D "src1W" _ rfl, D "src1H" _ rfl, D "src1C" _ rfl, D "src2W" _ rfl, D "src2H" _ rfl, D "src2C" _ rfl⟩,
    ⟨w1, a1, c1, w2, a2, c2⟩, ⟨w3, a3, c3, w4, a4, c4⟩, ⟨w5, a5, c5⟩⟩

/-! ## The arithmetic block -/

/-- The op is one a task of geometry `g` carries: a binary op for a two-source task, otherwise
    `abs`, `square` or a chain with at least one constant. -/
def PeOpFits (op : PeOp) (g : PeGeom) : Prop :=
  match op with
  | .binary _ _ _ _ => g.twoSrc = true
  | .chain inScale bias scale =>
    g.twoSrc = false ∧ (inScale.isSome = true ∨ bias.isSome = true ∨ scale.isSome = true)
  | _ => g.twoSrc = false

theorem peOpFits_of_geomOk {op : PeOp} {d : TensorDims} (h : PeGeomOk op d) : PeOpFits op (peGeom op d) := by
  cases op <;> first | rfl | exact ⟨rfl, h.2⟩

/-- What the verifier reads in the arithmetic block of a task, given the result `r` of looking
    `peOp` up and a list `OA` containing the block's addresses. Either `peOp` is written, with an
    opcode legal for the source count, and is the only arithmetic register; or the task is a
    one-source chain: `peOp` is absent, the arithmetic registers are among the three constants,
    and at least one constant is written. -/
def PeArithOk (ws : Array DecodedWrite) (op : PeOp) (g : PeGeom) (r : Option DecodedWrite) (OA : List Nat) : Prop :=
  (∀ a ∈ peOpAddrs op, a ∈ OA) ∧
    ((∃ w, r = some w ∧ OA = [regPeOp] ∧
        (if g.twoSrc = true then
          (w.value != peOpAddValue && w.value != peOpMulValue && w.value != peOpMaxValue &&
            w.value != peOpMinValue && w.value != peOpSubValue) = false
         else (w.value != peOpAbsValue && w.value != peOpSquareValue) = false)) ∨
     (r = none ∧ OA = [regPeBias, regPeScale, regPeInScale] ∧ g.twoSrc = false ∧
        ((vFindWrite ws regPeBias).isNone && (vFindWrite ws regPeScale).isNone &&
          (vFindWrite ws regPeInScale).isNone) = false))

/-- **The arithmetic block as the verifier reads it**, the only op-specific part of a task:
    `abs`, `square` and the five binary ops write one legal `peOp` word, a chain its constants. -/
theorem peOp_arith {target : Target} {op : PeOp} {g : PeGeom} {t : PeTiling} {ws : Array DecodedWrite}
    (hReg : ∀ k ∈ peTaskWrites target op g t, RegIs ws k.1 k.2.1 k.2.2)
    (hA : ws.toList.map (·.byteAddr) = (peTaskWrites target op g t).map (·.1)) (hOp : PeOpFits op g) :
    ∃ (r : Option DecodedWrite) (OA : List Nat), vFindWrite ws regPeOp = r ∧ PeArithOk ws op g r OA := by
  have hIn : ∀ w ∈ peOpBlock op, RegIs ws w.byteAddr w.value none := fun w hw =>
    hReg (plainKey w) ((mem_peTaskWrites ..).mpr (by simp [List.mem_map_of_mem (f := plainKey) hw]))
  have hWord : ∀ v, peOpBlock op = [{ byteAddr := regPeOp, value := v }] →
      (if g.twoSrc = true then (v != peOpAddValue && v != peOpMulValue && v != peOpMaxValue && v != peOpMinValue &&
        v != peOpSubValue) = false else (v != peOpAbsValue && v != peOpSquareValue) = false) →
      ∃ (r : Option DecodedWrite) (OA : List Nat), vFindWrite ws regPeOp = r ∧ PeArithOk ws op g r OA := by
    intro v hv hLegal
    obtain ⟨h1, h2, -⟩ := hIn _ (hv ▸ List.mem_cons_self ..)
    exact ⟨_, [regPeOp], h1, by simp [peOpAddrs, hv], Or.inl ⟨_, rfl, rfl, by rw [h2]; exact hLegal⟩⟩
  rcases op with _ | _ | ⟨i, b, s⟩ | ⟨bop, xd, zd, rev⟩
  · exact hWord _ rfl (by rw [show g.twoSrc = false from hOp]; decide)
  · exact hWord _ rfl (by rw [show g.twoSrc = false from hOp]; decide)
  · obtain ⟨h2, hSome⟩ := hOp
    have hNone : vFindWrite ws regPeOp = none := by
      refine find_none_of_keys (A := (peTaskWrites target (.chain i b s) g t).map (·.1))
        (fun w hw => hA ▸ List.mem_map_of_mem hw) ?_
      have hFix : ∀ two direct, regPeOp ∉ peLowAddrs two direct ∧ regPeOp ∉ peHighAddrs two ∧
          regPeOp ∉ peBarAddrs two := by decide
      have := hFix g.twoSrc (g.l2 target t).direct
      rw [peTaskWrites_addrs]
      rcases i with _ | i <;> rcases b with _ | b <;> rcases s with _ | s <;>
        simp (decide := true) [peOpAddrs, peOpBlock, this]
    refine ⟨none, _, hNone, ?_, Or.inr ⟨rfl, rfl, h2, ?_⟩⟩
    · rcases i with _ | i <;> rcases b with _ | b <;> rcases s with _ | s <;> simp [peOpAddrs, peOpBlock]
    · rcases i with _ | i <;> rcases b with _ | b <;> rcases s with _ | s <;>
        simp only [peOpBlock, RegIs, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some,
          List.nil_append, List.cons_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true] at hIn <;>
        first
          | (simp at hSome; done)
          | simp [hIn]
  · exact hWord _ rfl (by rw [show g.twoSrc = true from hOp]; cases bop <;> decide)


/-! ## Words of the task -/

/-- The fields of the result dependency word of task `0`. -/
theorem decode_peResDep (target : Target) (direct : Bool) :
    decodeFieldChecked resDepLayout (peResDepWord target direct) "code" = .ok (resDepCode target) ∧
    decodeFieldChecked resDepLayout (peResDepWord target direct) "task" = .ok 0 ∧
    decodeFieldChecked resDepLayout (peResDepWord target direct) "direct" = .ok (if direct then 1 else 0) := by
  cases target <;> cases direct <;> exact ⟨rfl, rfl, rfl⟩

theorem except_map_ok {α β : Type} (f : α → β) (a : α) : f <$> (Except.ok a : Except String α) = Except.ok (f a) :=
  rfl

/-- The plain writes of a task below the arithmetic block. -/
@[pe_blocks] def pePre (g : PeGeom) (t : PeTiling) (l2 : PeL2Layout) : List RegWrite :=
  peDimsBlock g.out t g.twoSrc ++ g.src2Part (peBcastBlock g.out g.src1) ++ peTargetCfgBlock ++
    peSrcCfgBlock g.twoSrc ++ peSrc1L2Block l2 ++ g.src2Part (fun _ => peSrc2L2Block l2) ++ peResL2Block l2 ++
    peStagedPart l2

/-- The plain writes of a task above the arithmetic block. -/
@[pe_blocks] def pePost (g : PeGeom) : List RegWrite :=
  peDmaCfg regSrc1DmaCfg ++ g.src2Part (fun _ => peDmaCfg regSrc2DmaCfg) ++
    peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride g.src1 ++
    g.src2Part (peDmaStrides regSrc2DmaRowStride regSrc2DmaPlaneStride) ++ peDmaFmt regSrc1Fmt ++
    g.src2Part (fun _ => peDmaFmt regSrc2Fmt) ++ peResDmaBlock g.out

/-- The writes of a task are the shared ones around the arithmetic block of its op. -/
theorem peTaskWrites_split (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    peTaskWrites target op g t = (pePre g t (g.l2 target t)).map plainKey ++ ((peOpBlock op).map plainKey ++
      ((pePost g).map plainKey ++ peBarKeys target g (g.l2 target t).direct)) := by
  simp only [peTaskWrites, peSorted, pePre, pePost, List.map_append, List.append_assoc]

/-! ## The task verifier -/

/-- Membership of an explicit key in the writes of a task, by unfolding them. -/
local macro "pe_mem" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [pe_blocks, plainKey, $hs,*])

-- The unfolded verifier is one term of about 1,500 lines with deeply nested join points; `simp`
-- needs more than the default recursion depth to traverse it. It is evaluated six times in this
-- one proof (one-source with a `peOp` word, one-source chain, two-source; each direct and staged);
-- two evaluations fit the default 200000 heartbeats.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
/-- **The PE task verifier accepts a task of geometry `g`** whose decoded writes are
    `peTaskWrites target op g t`, for every op that fits `g` and every legal tiling. The verifier
    is evaluated once; the source count, the kind of arithmetic block and the direct flag only
    select which of its branches the same facts are used in. -/
theorem verifyPeTaskMulti_geom {target : Target} {op : PeOp} {g : PeGeom} {t : PeTiling} {info : HwxInfo}
    {task : DecodedTask} {nWords : Nat}
    (hK : task.writes.toList.map writeKey = peTaskWrites target op g t)
    (hIdx : task.taskIndex = 0) (hHdr : task.header = peTaskHeader target nWords) (h9 : 9 ≤ nWords)
    (h7ff : nWords ≤ 0x7ff) (hTgt : info.target = target)
    (hZero : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hGS : PeGeomSurfaces g info) (hOp : PeOpFits op g) (hv : g.Valid target t) (hplane : g.PlaneFits) :
    ∃ fp, verifyPeTaskMulti 1 false false info task = .ok fp := by
  obtain ⟨ho, hs1, hsh, hk4, hkM, hth1, hthh, -⟩ :=
    (validatePeTiling_ok_iff target g.out g.src1 g.src2Dims t).mp hv
  have hRng := peTask_ranges target g.out g.src1 g.src2Dims t hv
  rw [show computePeL2Layout target g.out g.src1 g.src2Dims t = g.l2 target t from rfl] at hRng
  obtain ⟨-, -, -, hth, hk9, -, hRow1, hU1, hRb, hDrow, hDu, hB2, hRow2, hU2, hh1, hw1, hh2, hw2⟩ := hRng
  have hReg := regs_of_keys hK (peTaskWrites_nodup target op g t)
  have hA : task.writes.toList.map (·.byteAddr) = (peTaskWrites target op g t).map (·.1) := by
    rw [← hK, List.map_map]; rfl
  obtain ⟨rOp, OA, hOpF, hOpSub, hOpCase⟩ := peOp_arith hReg hA hOp
  have hAddrs : AddrsIn task.writes (peLowAddrs g.twoSrc (g.l2 target t).direct ++ OA ++ peHighAddrs g.twoSrc ++
      peBarAddrs g.twoSrc) := by
    intro w hw
    have hm : w.byteAddr ∈ (peTaskWrites target op g t).map (·.1) := hA ▸ List.mem_map_of_mem hw
    rw [peTaskWrites_addrs] at hm
    simp only [List.mem_append] at hm ⊢
    exact hm.imp_left (Or.imp_left (Or.imp_right (hOpSub _)))
  have hAll : ∀ k ∈ (pePre g t (g.l2 target t)).map plainKey ++ ((pePost g).map plainKey ++
      peBarKeys target g (g.l2 target t).direct), RegIs task.writes k.1 k.2.1 k.2.2 := fun k hk => hReg k (by
    rw [peTaskWrites_split]
    simp only [List.mem_append] at hk ⊢
    exact hk.imp_right Or.inr)
  have R : ∀ a v slot, (a, v, slot) ∈ peTaskWrites target op g t → RegIs task.writes a v slot :=
    fun _ _ _ h => hReg _ h
  have hSrc : PeSrcPortOk info task.writes g.src1 g.bar1 regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
        regSrc1DmaPlaneStride regSrc1Dep regSrc1DmaCfg "src1Dep" ∧
      ∀ p ∈ g.src2, PeSrcPortOk info task.writes p.1 p.2 regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride
        regSrc2DmaPlaneStride regSrc2Dep regSrc2DmaCfg "src2Dep" ∧ PeBcastOk g.out g.src1 p.1 := by
    refine ⟨peSrcPort_ok (Or.inl rfl) hZero hGS.src1 (R _ _ _ (by pe_mem []))
      (R _ _ _ (by pe_mem [])) (R _ _ _ (by pe_mem []))
      (R _ _ _ (by pe_mem [])) (R _ _ _ (by pe_mem []))
      (R _ _ _ (by pe_mem [])) hs1 (Nat.le_trans (pePlane_le hh1 hw1) hplane), ?_⟩
    rintro ⟨s2, b2⟩ hp
    have hp' : g.src2 = some (s2, b2) := hp
    have hd2 : g.src2Dims = some s2 := by simp [PeGeom.src2Dims, hp']
    rw [hd2] at hsh hh2 hw2
    obtain ⟨hs2, hc, hoEq⟩ := hsh
    exact ⟨peSrcPort_ok (Or.inr rfl) hZero (hGS.src2 _ hp) (R _ _ _ (by pe_mem [hp']))
      (R _ _ _ (by pe_mem [hp']))
      (R _ _ _ (by pe_mem [hp']))
      (R _ _ _ (by pe_mem [hp']))
      (R _ _ _ (by pe_mem [hp']))
      (R _ _ _ (by pe_mem [hp'])) hs2
      (Nat.le_trans (pePlane_le hh2 hw2) hplane), hoEq ▸ peBcast_ok g.src1 s2 hs1 hs2 hc⟩
  have hRes : PeDmaPortOk info task.writes g.out g.resBar .output regResBaseLo regResBaseHi regResDmaRowStride
      regResDmaPlaneStride :=
    peDmaPort_ok hGS.out (R _ _ _ (by pe_mem []))
      (R _ _ _ (by pe_mem [])) (R _ _ _ (by pe_mem []))
      (R _ _ _ (by pe_mem [])) ho hplane
  have hBars := hGS.bars
  have hEq : g.src2 = none → g.out = g.src1 := fun h => by
    have hd : g.src2Dims = none := by simp [PeGeom.src2Dims, h]
    rw [hd] at hsh
    exact hsh.symm
  have eL1 := fun h => peL2_oneSrc target g t h (hEq h)
  have eL := peL2_fields target g t
  have hL2 := vCheckTaskL2Accesses_pe target g t hv
  have hHdr' := fun msg => vVerifyTaskHeader9_pe target task nWords msg hIdx hHdr h9 h7ff
  have hDup := fun msg => vCheckNoDuplicateWrites_ok task.writes msg
    (by rw [hA]; exact peTaskWrites_nodup target op g t)
  have hNone := fun a ha => find_none_of_keys hAddrs (a := a) ha
  have hOm := fun addrs reason msg hh => vCheckOmitted_ok task.writes addrs reason msg hAddrs hh
  have hAllowed := fun allowed msg hh => vCheckAllowedRegs_ok task.writes allowed msg hAddrs hh
  have hUnm := fun msg hh => vCheckNoUnmodelledDmaRegs_ok task.writes msg hAddrs hh
  unfold DimsInRange at ho
  have hDimW := fun name => decode_dim16 name g.out.w ho.2.2.2.2.2
  have hDimH := fun name => decode_dim16 name g.out.h ho.2.2.2.1
  have hDimT := fun name => decode_dim16 name t.tileHeight hth
  have hM5 : ∀ two, peTileM two t.k t.tileHeight ≤ 5 := fun two => by
    have : peMaxK two ≤ 9 := by unfold peMaxK; split <;> omega
    unfold peTileM
    omega
  have hTile := fun two => decode_peTile t.k (peTileM two t.k t.tileHeight) (by omega) (by have := hM5 two; omega)
  have hMeq : min (9 - t.k) (vCeilLog2 t.tileHeight) = peTileM false t.k t.tileHeight ∧
      min (8 - t.k) (vCeilLog2 t.tileHeight) = peTileM true t.k t.tileHeight := ⟨rfl, rfl⟩
  have hMode : decodeFieldChecked peCommonLayout peCommonOneSrcValue "mode" = .ok peCommonOneSrcValue ∧
      decodeFieldChecked peCommonLayout peCommonTwoSrcValue "mode" = .ok peCommonTwoSrcValue := ⟨rfl, rfl⟩
  have U : ∀ n : Nat, n ≤ maxU32Nat → n.toUInt32.toNat = n := u32_toNat_of_le
  have UM := fun two => U (peTileM two t.k t.tileHeight) (by have := hM5 two; unfold maxU32Nat; omega)
  have hSrcCfg := fun msg pn pp => And.intro (vDecodeSrcPortCfg_first "src1Cfg" msg pn pp (Or.inl rfl))
    (vDecodeSrcPortCfg_first "src2Cfg" msg pn pp (Or.inr rfl))
  have hResCfg := fun b msg => vDecodeResPortCfg_single b msg
  have hKsR := R regKernelStage kernelStageNoKernValue none (by pe_mem [])
  have hKs := fun msg => vVerifyKernelStageMulti_noKernel_last task.writes 0 msg hKsR.1 hKsR.2.1
  have hOutR : ∀ w ∈ [(regOut0, out0Value), (regOut1, out1Value), (regOut2, out2FormValue), (regOut3, out3Value),
      (regOut4, out4Value), (regOut5, out5Value)], RegIs task.writes w.1 w.2 none := fun w hw =>
    R _ _ _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> pe_mem [])
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hOutR
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hOutR
  have hOut := fun msg => vVerifyOutputStageMulti_last task.writes msg o0.1 o0.2.1 o1.1 o1.2.1 o2.1 o2.2.1 o3.1 o3.2.1
    o4.1 o4.2.1 o5.1 o5.2.1
  have hDL : (g.l2 target t).direct = true → (decide (g.out.w > 1 <<< t.k) && ((1 <<< t.k) % 32 != 0)) = false :=
    fun hb' => vPeIsDirect_dl target g.out.w t.k (eL.2.2.2.2.2.2.2.1 ▸ hb')
  unfold l2CapacityBytes at hRow1 hU1 hRb hB2 hRow2 hU2
  generalize hL : g.l2 target t = L at *
  generalize hb : L.direct = b at *
  obtain ⟨hRDc, hRDt, hRDd⟩ := decode_peResDep target b
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;>
    rcases hOpCase with ⟨w, rfl, rfl, hOpX⟩ | ⟨rfl, rfl, h2, hOpX⟩
  -- A chain is a one-source task.
  all_goals first | (simp [PeGeom.twoSrc] at h2; done) | skip
  -- A one-source task reads the output shape, and stages its result with the strides of the source.
  all_goals first | (obtain rfl : o = s1 := hEq rfl; replace eL1 := eL1 rfl; rw [eL1.1, eL1.2] at eL;
                     replace eL := And.intro eL1 eL) | skip
  all_goals
    cases b
  all_goals
    simp only [pe_blocks, plainKey, RegIs, PeSrcPortOk, PeDmaPortOk, PeBcastOk, peL2Accesses, peMaxK, hb,
      List.forall_mem_cons, List.not_mem_nil, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte, false_imp_iff, implies_true, and_true, true_and,
      forall_const, src2CfgEnabledValue_eq] at hAll hSrc hRes eL hL2 hBars hOpX hNone hOm hUnm ho hkM hthh hDimW hDimH
    simp only [pe_blocks, Bool.false_eq_true, ↓reduceIte] at hAllowed
    unfold verifyPeTaskMulti
    simp (decide := true) (disch := decide) only [↓exceptBindHead, ↓exceptIteHead, ↓reduceIte, hTgt, hIdx, hHdr',
      hDup, hUnm, hOm, hNone, hOpF, hOpX, beq_self_eq_true, bne_self_eq_false, Nat.zero_add, vRequireWrite_def, hAll, hDimW, hDimH,
      hDimT, hMode, pure, Except.pure, except_map_ok, peL2Whole_fold,
      U o.w (by unfold maxU32Nat; omega), U o.h (by unfold maxU32Nat; omega), U o.c (by unfold maxU32Nat; omega),
      U t.tileHeight (by unfold maxU32Nat; omega), U t.k (by unfold maxU32Nat; omega), UM, hTile, hMeq,
      U L.row1 (by unfold maxU32Nat; omega), U L.u1 (by unfold maxU32Nat; omega),
      U L.resBase (by unfold maxU32Nat; omega), U L.src2Base (by unfold maxU32Nat; omega),
      U L.row2 (by unfold maxU32Nat; omega), U L.u2 (by unfold maxU32Nat; omega),
      U L.drow (by unfold maxU32Nat; omega), U L.du (by unfold maxU32Nat; omega),
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true, or_self, false_and,
      ite_self, Bool.not_true,
      show o.w ≠ 0 by omega, show o.h ≠ 0 by omega, show o.c ≠ 0 by omega, Nat.not_lt.2 ho.2.1, Nat.not_lt.2 hk4,
      Nat.not_lt.2 hkM, show t.tileHeight ≠ 0 by omega, Nat.not_lt.2 hthh, hSrcCfg, hResCfg, hSrc, hRes, hBars,
      Nat.le_refl, decide_true, eL, hDL, hL2, hKs, hOut, hAllowed, hRDc, hRDt, hRDd, hZero, Bool.true_and,
      Bool.false_and, Nat.lt_irrefl, Nat.sub_self, Nat.zero_mod, List.push_toArray, List.cons_append, List.nil_append,
      List.append_toArray, show UInt32.toNat 0 = 0 from rfl]
    exact ⟨_, rfl⟩

/-- **The PE task verifier accepts the emitted task** of every op, for every legal tiling. -/
theorem verifyPeTaskMulti_pe {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray}
    {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target op d t hwx info text task nWords) (hG : PeGeomOk op d)
    (hv : (peGeom op d).Valid target t) (hplane : (peGeom op d).PlaneFits) :
    ∃ fp, verifyPeTaskMulti 1 false false info task = .ok fp :=
  verifyPeTaskMulti_geom h.writes h.task_index h.header h.words_ge h.words_le h.info_target h.bar_config
    h.geomSurfaces (peOpFits_of_geomOk hG) hv hplane

/-! ## The whole-program entry point -/

/-- A task that writes `peTile` is classified as a PE op task when its `peCommon` word is the
    one-source or the two-source mode. -/
theorem classifyTask_peOp_mode (task : DecodedTask) (two : Bool) {wT wC : DecodedWrite}
    (hT : vFindWrite task.writes regPeTile = some wT) (hC : vFindWrite task.writes regPeCommon = some wC)
    (hV : wC.value = peCommonWord two) : classifyTask task = .peOp := by
  unfold classifyTask
  cases two <;> simp (decide := true) only [hT, hC, hV, peCommonWord_false, peCommonWord_true, Option.isSome_some,
    Bool.true_or, ↓reduceIte]

/-- **The verifier accepts the emitted program** of every op: one PE task, no hazard pass (a
    single task), one verified task. -/
theorem verifyHwxTasks_pe {target : Target} {op : PeOp} {d : TensorDims} {t : PeTiling} {hwx : ByteArray}
    {info : HwxInfo} {text : ByteArray} {task : DecodedTask} {nWords : Nat}
    (h : PeProgramEmitted target op d t hwx info text task nWords) (hG : PeGeomOk op d)
    (hv : (peGeom op d).Valid target t) (hplane : (peGeom op d).PlaneFits) :
    verifyHwxTasks hwx info (requireKnownTask := true) = .ok 1 := by
  obtain ⟨fp, hfp⟩ := verifyPeTaskMulti_pe h hG hv hplane
  have hReg := regs_of_keys h.writes (peWrites_nodup target op d t)
  have hT := hReg (regPeTile, t.k.toUInt32 ||| (peTileM (peGeom op d).twoSrc t.k t.tileHeight).toUInt32 <<< 4, none)
    (by simp [peWrites, mem_peTaskWrites, peDimsBlock, plainKey])
  have hC := hReg (regPeCommon, peCommonWord (peGeom op d).twoSrc, none)
    (by simp [peWrites, mem_peTaskWrites, peDimsBlock, plainKey])
  have hCls := classifyTask_peOp_mode task _ hT.1 hC.1 hC.2.1
  unfold verifyHwxTasks verifyHwxTasksSummary
  simp (decide := true) only [↓exceptBindHead, ↓reduceIte, h.text_slice, h.decoded, h.no_kernel, hCls, hfp, pure,
    Except.pure, List.size_toArray, List.length_cons, List.length_nil, vMaxTasks_def, List.forIn_toArray,
    List.forIn_cons, List.forIn_nil]
  rfl

end Vane.Proofs.Core
