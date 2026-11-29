import Vane.Proofs.Core.SuccessHwxLoops
import Vane.Proofs.Core.PeEmit

/-!
# `emitHwx` succeeds

`emitHwx_ok`: `Vane.Hwx.emitHwx` succeeds on a program with no kernel, no scratch, no relocations,
no note and the default BAR table slot whenever

* its task stream encodes, with between 1 and `recordLimit` records;
* it has 2 to 4 surfaces, each satisfying `SurfaceOk`, with pairwise distinct short names and
  symbol names, at least one input and exactly one output;
* its identifier, if any, is ASCII of at most 4079 bytes;
* the `__TEXT` payload (task stream padded to 64 bytes, then the constants) fits 256 MiB, and the
  16 KiB-rounded `__TEXT` plus the surfaces' alloc sizes fit the 512 MiB non-guard address space.

No separate file-size condition is needed: header, load commands, symbol table and string table
take less than 1 MiB together (`fileSize_bound`), which is the slack between `maxFileSize` and
256 MiB.

The proof walks the unfolded `do` block once, front to back: every `if … then throw` is passed
with `exOk_if_throw_neg`, every bind with `exOk_bind_ok` / `exOk_bind_ex`, and the loops and encoders
with the success lemmas of `SuccessHwxLoops` and `SuccessHwxCmds`. The internal check that the
load commands end at `headerEnd` holds because both sides are the same sum of command sizes.

`emitHwx_pe_ok` is the instance for the single-task PE program of `compilePe`, for every op
(two or three surfaces).
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Program
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-! ## Stepping through a `do` block that must succeed -/

/-- The computation succeeds. Stated without a binder so that the `have`s of an unfolded `do`
    block stay at the top of the goal, where `extract_lets` can name its join points. -/
def ExOk {α : Type} (x : Except String α) : Prop := ∃ b, x = .ok b

theorem exOk_bind_ok {α β : Type} {m : Except String α} {a : α} {f : α → Except String β}
    (hm : m = .ok a) (hf : ExOk (f a)) : ExOk (m >>= f) := by
  rw [hm]; exact hf

theorem exOk_bind_ex {α β : Type} {m : Except String α} {f : α → Except String β} {Q : α → Prop}
    (hm : ∃ a, m = .ok a ∧ Q a) (hf : ∀ a, Q a → ExOk (f a)) : ExOk (m >>= f) := by
  obtain ⟨a, ha, hq⟩ := hm
  rw [ha]; exact hf a hq

theorem exOk_if_throw_neg {α : Type} {c : Prop} [Decidable c] {msg : String} {e : Except String α}
    (hc : ¬ c) (he : ExOk e) : ExOk (if c then (throw msg >>= fun (_ : PUnit) => e) else e) := by
  simp only [hc, ↓reduceIte]; exact he

theorem exOk_ite_neg {α : Type} {c : Prop} [Decidable c] {t e : Except String α}
    (hc : ¬ c) (he : ExOk e) : ExOk (if c then t else e) := by
  simp only [hc, ↓reduceIte]; exact he

/-- The total byte size of a list of commands is at most `B` per command. -/
theorem foldl_size_le (arr : Array ByteArray) (B : Nat) (h : ∀ j, j < arr.size → arr[j]!.size ≤ B) :
    arr.foldl (fun acc c => acc + c.size) 0 ≤ B * arr.size := by
  rw [foldl_sum_eq_range'_sum]
  have hAux : ∀ k, k ≤ arr.size → ((List.range' 0 k).map (fun j => arr[j]!.size)).sum ≤ B * k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      rw [range'_append 0 k 1, List.map_append, List.sum_append]
      simp only [Nat.zero_add, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have := ih (by omega)
      have := h k (by omega)
      rw [Nat.mul_succ]
      omega
  exact hAux arr.size (Nat.le_refl _)

/-- Appending a list of commands succeeds and adds their total size. -/
theorem append_chunks_ok (arr : Array ByteArray) (out0 : ByteArray) :
    ∃ res, forIn (m := Except String) arr out0 (fun c out => pure (.yield (out ++ c))) = .ok res ∧
      res.size = out0.size + arr.foldl (fun acc c => acc + c.size) 0 := by
  refine ⟨_, forIn_except_append_chunks arr out0, ?_⟩
  rw [foldl_sum_eq_range'_sum]
  exact (forIn_append_chunks_spec arr out0).2.1

/-- The emitted file fits `maxFileSize` whenever the `__TEXT` payload fits 256 MiB: the header,
    the load commands, the symbol table and the string table take less than 1 MiB together. -/
theorem fileSize_bound (n nb nt pdsz ib txt sy st : Nat) (hn : n ≤ 4) (hb : nb ≤ 32 * 4) (ht : nt ≤ 0x4000 * 4)
    (hpd : pdsz = progDescLinearSize) (hib : ib ≤ 4096) (htxt : txt ≤ maxSegmentVmSize) (hsy : sy ≤ 64)
    (hst : st ≤ 33) :
    alignUp (alignUp (32 + (72 + 0 + (72 + 2 * 80) + 0 + n * (72 + 80) + 24 + nb + nt + pdsz + ib + 0)) pageSize +
      txt) 8 + sy + st ≤ maxFileSize := by
  have h1 := alignUp_lt_add (32 + (72 + 0 + (72 + 2 * 80) + 0 + n * (72 + 80) + 24 + nb + nt + pdsz + ib + 0))
    pageSize (by decide)
  have h2 := alignUp_lt_add (alignUp (32 + (72 + 0 + (72 + 2 * 80) + 0 + n * (72 + 80) + 24 + nb + nt + pdsz + ib + 0))
    pageSize + txt) 8 (by decide)
  have hp : pageSize = 0x4000 := rfl
  unfold maxFileSize
  unfold progDescLinearSize at hpd
  unfold maxSegmentVmSize at htxt
  omega

theorem alignUp_le_of_dvd (x : Nat) (h : x ≤ maxSegmentVmSize) : alignUp x pageSize ≤ maxSegmentVmSize := by
  have h1 := alignUp_lt_add x pageSize (by decide)
  have h2 := alignUp_dvd_local x pageSize (by decide)
  unfold maxSegmentVmSize pageSize at *
  omega

/-- **`emitHwx` succeeds** on a program without kernel, scratch, relocations or note whose
    surfaces are well formed and whose segments fit the address-space limits. -/
theorem emitHwx_ok (prog : HwxProgram) (enc : EncodedTaskStream)
    (hEnc : encodeTaskStream prog.target prog.taskStream = .ok enc)
    (hRec : 1 ≤ enc.recordCount ∧ enc.recordCount ≤ enc.recordLimit)
    (hNote : prog.noteVersion = none) (hSlot : prog.barTableSlot = 6) (hConst : 0 < prog.constants.size)
    (hKern : prog.kernel = none) (hScr : prog.scratch = none) (hRel : prog.relocations = #[])
    (hWork : prog.workHint = none)
    (hCnt : 2 ≤ prog.surfaces.size ∧ prog.surfaces.size ≤ 4)
    (hOk : ∀ i, i < prog.surfaces.size → SurfaceOk prog.surfaces[i]!)
    (hShort : (prog.surfaces.toList.map (·.shortName)).Nodup)
    (hSym : (prog.surfaces.toList.map (·.symbolName)).Nodup)
    (hIn : 1 ≤ prog.surfaces.toList.countP (fun s => s.direction == .input))
    (hOut : prog.surfaces.toList.countP (fun s => s.direction == .output) = 1)
    (hIdent : ∀ s, prog.ident = some s → AsciiName s ∧ s.toUTF8.size ≤ 4079)
    (hText : alignUp enc.bytes.size 64 + prog.constants.size ≤ maxSegmentVmSize)
    (hVm : alignUp (alignUp enc.bytes.size 64 + prog.constants.size) pageSize +
      (prog.surfaces.toList.map (fun s => (specAlloc s).toNat)).sum ≤ maxTotalNonGuardVmSize) :
    ∃ bs, emitHwx prog = .ok bs := by
  show ExOk (emitHwx prog)
  obtain ⟨target, surfaces, constants, kernel, scratch, taskStream, relocations, workHint, idn, noteVersion,
    barTableSlot⟩ := prog
  dsimp only at hEnc hNote hSlot hConst hKern hScr hRel hWork hCnt hOk hShort hSym hIn hOut hIdent hText hVm
  subst hNote hSlot hKern hScr hRel hWork
  unfold emitHwx
  refine exOk_if_throw_neg (by simp) ?_
  refine exOk_bind_ok (m := pure 0x70) (a := 0x70) rfl ?_
  refine exOk_if_throw_neg (by
    cases constants with
    | mk d => simp only [ByteArray.isEmpty, ByteArray.size, beq_iff_eq] at hConst ⊢; omega) ?_
  refine exOk_if_throw_neg (by simp; omega) ?_
  obtain ⟨⟨ic, oc, ss, sy, plans⟩, hRes, hIc, hOc, hPl⟩ := surfVal_loop_ok surfaces hOk hShort hSym
  dsimp only at hIc hOc hPl
  subst hIc hOc hPl
  refine exOk_bind_ok hRes ?_
  refine exOk_if_throw_neg (show ¬ (_ < 1) by omega) ?_
  refine exOk_if_throw_neg (show ¬ ((_ != 1) = true) by rw [hOut]; simp) ?_
  refine exOk_bind_ok hEnc ?_
  refine exOk_if_throw_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ?_
  refine exOk_bind_ok (m := pure none) (a := none) rfl ?_
  refine exOk_bind_ok (m := pure none) (a := none) rfl ?_
  refine exOk_if_throw_neg (show ¬ (2 + 0 + 0 + surfaces.size > 8) by omega) ?_
  refine exOk_if_throw_neg (show ¬ (2 + 0 + 0 + surfaces.size > 8) by omega) ?_
  have hp : pageSize = 0x4000 := rfl
  have hMS : maxSegmentVmSize = 0x10000000 := rfl
  have hMU : maxU64Nat = 0xffffffffffffffff := rfl
  have hMT : maxTotalNonGuardVmSize = 0x20000000 := rfl
  have hTV := alignUp_le_of_dvd (alignUp enc.bytes.size 64 + constants.size) hText
  refine exOk_if_throw_neg (show ¬ (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize > maxSegmentVmSize) by omega) ?_
  have hPg : pageSize.toUInt64.toNat = pageSize := rfl
  have hCR : (alignUp enc.bytes.size 64).toUInt64.toNat = alignUp enc.bytes.size 64 :=
    u64_toNat_of_le _ (by omega)
  have hTVn : (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize).toUInt64.toNat =
      alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize :=
    u64_toNat_of_le _ (by omega)
  refine exOk_bind_ok (addU64_ok_of_le _ _ _ (by
    rw [hPg, hCR]; omega)) ?_
  refine exOk_bind_ok (addU64_ok_of_le _ _ _ (by
    rw [hPg, hTVn]; omega)) ?_
  have hSum : ((surfaces.map specPlan).toList.map (·.2.2.2.toNat)).sum =
      (surfaces.toList.map (fun s => (specAlloc s).toNat)).sum := by
    simp [specPlan, Function.comp_def]
  have hVmT : (pageSize.toUInt64 + (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize).toUInt64).toNat =
      pageSize + alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize := by
    rw [UInt64.toNat_add, hPg, hTVn]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨⟨vmF, ordF, addrs, ords, tot⟩, hVmLoop, hTot, hAddrSz⟩ := surfVm_loop_ok (surfaces.map specPlan)
    (pageSize.toUInt64 + (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize).toUInt64) (1 + 2) (by
      rw [hVmT, hSum]; omega)
  dsimp only at hTot hAddrSz
  refine exOk_bind_ok hVmLoop ?_
  have hA2 : alignUp (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize) pageSize =
      alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize :=
    alignUp_id_of_dvd _ _ (alignUp_dvd_local _ _ (by decide))
  refine exOk_if_throw_neg (show ¬ (0 + alignUp (alignUp (alignUp enc.bytes.size 64 + constants.size) pageSize) pageSize +
      0 + tot > maxTotalNonGuardVmSize) by rw [hA2, hTot, hSum]; omega) ?_
  refine exOk_ite_neg (by simp) ?_
  refine exOk_if_throw_neg (show ¬ ((min tot maxU32Nat).toUInt32.toNat > tot) by
    rw [u32_toNat_of_le _ (Nat.min_le_right _ _)]; exact Nat.not_lt.mpr (Nat.min_le_left _ _)) ?_
  obtain ⟨pd, hPd, hPdSz, _⟩ := buildProgramDescriptor_spec pageSize.toUInt64
    (pageSize.toUInt64 + (alignUp enc.bytes.size 64).toUInt64) none addrs none 0x70 (enc.bytes.size / 4).toUInt32
    enc.taskCount.toUInt32 enc.recordCount.toUInt32 (min tot maxU32Nat).toUInt32 none (Or.inr rfl)
  refine exOk_bind_ok hPd ?_
  have hPSz : (surfaces.map specPlan).size = surfaces.size := Array.size_map ..
  have hP1 : ∀ i, i < (surfaces.map specPlan).size → (surfaces.map specPlan)[i]!.1 = surfaces[i]! := by
    intro i hi
    rw [getElem!_pos _ i hi, Array.getElem_map, getElem!_pos surfaces i (by omega)]
    rfl
  obtain ⟨⟨bC0, tC0⟩, hCmd, hBsz, hTsz, hCmdSz⟩ := cmdBuild_loop_ok (surfaces.map specPlan) addrs
    (fun i hi => by rw [hP1 i hi]; exact hOk i (by omega))
  dsimp only at hBsz hTsz hCmdSz
  refine exOk_bind_ok hCmd ?_
  extract_lets -underBinder +onlyGivenNames bC tC jpId
  have hbC : bC = bC0 := rfl
  have htC : tC = tC0 := rfl
  clear_value bC tC
  subst hbC htC
  suffices hK : ∀ ic? : Option ByteArray, (∀ c, ic? = some c → c.size ≤ 4096) → ExOk (jpId ic?) by
    cases idn with
    | none => exact exOk_bind_ok (m := pure none) (a := none) rfl (hK none (fun _ h => by cases h))
    | some a =>
      obtain ⟨c, hc, hq⟩ := identCmdSpec_ex a (hIdent a rfl).1 (hIdent a rfl).2
      exact exOk_bind_ok hc (exOk_bind_ok (m := pure (some c)) (a := some c) rfl
        (hK (some c) (fun _ h => by cases h; exact hq)))
  intro ic? hIc
  dsimp -zeta -zetaHave only [jpId]
  clear jpId
  refine exOk_bind_ok (m := pure none) (a := none) rfl ?_
  refine exOk_if_throw_neg (show ¬ (2 + 0 + 0 + surfaces.size + 1 + bC.size + tC.size + 1 +
      (if ic?.isSome = true then 1 else 0) + 0 > 64) by
    have : (if ic?.isSome = true then 1 else 0) ≤ 1 := by split <;> omega
    omega) ?_
  obtain ⟨⟨strtab, symEntries⟩, hSymLoop, hStrSz, hSymSz⟩ := symtab_loop_ok (surfaces.map specPlan) ords addrs
    (fun i hi => by rw [hP1 i hi]; exact (hOk i (by omega)).short_le)
  dsimp only at hStrSz hSymSz
  refine exOk_bind_ok hSymLoop ?_
  have hBsum := foldl_size_le bC 32 (fun j hj => Nat.le_of_eq (hCmdSz j (by omega)).1)
  have hTsum := foldl_size_le tC 0x4000 (fun j hj => (hCmdSz j (by omega)).2)
  have hIcSz : (Option.map (fun x => x.size) ic?).getD 0 ≤ 4096 := by
    cases ic? with
    | none => exact Nat.zero_le _
    | some c => exact hIc c rfl
  refine exOk_if_throw_neg (Nat.not_lt.mpr (fileSize_bound (surfaces.map specPlan).size
    (Array.foldl (fun acc c => acc + c.size) 0 bC) (Array.foldl (fun acc c => acc + c.size) 0 tC) pd.size
    ((Option.map (fun x => x.size) ic?).getD 0) (alignUp enc.bytes.size 64 + constants.size) symEntries.size
    strtab.size (by omega) (by omega) (by omega) (by rw [hPdSz]; rfl) hIcSz (by omega) (by omega) (by omega))) ?_
  obtain ⟨cPZ, hPZ, hPZsz⟩ := segHeaderSpec_ex "__PAGEZERO" 0 pageSize.toUInt64 0 0 0 0 4 (by decide) (by decide)
  refine exOk_bind_ok hPZ ?_
  refine exOk_bind_ex (segHeaderSpec_ex "__TEXT" _ _ _ _ _ _ _ (by decide) (by decide)) (fun cTSeg hTSeg => ?_)
  refine exOk_bind_ex (sectHeaderSpec_ex "__text" "__TEXT" _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide)) (fun cTSecT hTSecT => ?_)
  refine exOk_bind_ex (sectHeaderSpec_ex "__const" "__TEXT" _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide)) (fun cTSecC hTSecC => ?_)
  refine exOk_bind_ex (fvmlib_loop_ok (surfaces.map specPlan) addrs _) (fun outFvm hFvm => ?_)
  refine exOk_bind_ex (append_chunks_ok bC _) (fun outBuf hBuf => ?_)
  refine exOk_bind_ex (append_chunks_ok tC _) (fun outTens hTens => ?_)
  simp only [ByteArray.size_append, pushU32LE_size, ByteArray.size_empty, hPZsz, hTSeg, hTSecT, hTSecC] at hFvm hBuf hTens
  extract_lets -underBinder +onlyGivenNames o1 o2 jpA
  suffices hK : ExOk (jpA () (match ic? with | some c => o2 ++ c | none => o2)) by
    cases ic? <;> exact hK
  have hOutSz : (match ic? with | some c => o2 ++ c | none => o2).size =
      32 + (72 + 0 + (72 + 2 * 80) + 0 + (surfaces.map specPlan).size * (72 + 80) + 24 +
        Array.foldl (fun acc c => acc + c.size) 0 bC + Array.foldl (fun acc c => acc + c.size) 0 tC + pd.size +
        (Option.map (fun x => x.size) ic?).getD 0 + 0) := by
    cases ic? <;> simp only [o2, o1, ByteArray.size_append, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some] <;> omega
  generalize (match ic? with | some c => o2 ++ c | none => o2) = o3 at hOutSz ⊢
  dsimp -zeta -zetaHave only [jpA]
  clear jpA
  refine exOk_if_throw_neg (by rw [hOutSz]; simp) ?_
  refine exOk_ite_neg (by simp) ?_
  exact ⟨_, rfl⟩

/-! ## The PE program -/

/-- A surface with `n = 1`, row stride `row ≥ 2 w`, tight plane and batch strides, a section of
    the span or of the page-rounded span, and a page-rounded alloc size satisfies `SurfaceOk` when
    the page-rounded span fits a 256 MiB segment. -/
theorem surfaceOk_of_fields (s : SurfaceSpec) (c h w row : Nat) (useSpan : Bool)
    (hn : s.n = 1) (hcs : s.channels = c.toUInt32) (hhs : s.height = h.toUInt32) (hws : s.width = w.toUInt32)
    (hrs : s.rowStride = row.toUInt64) (hps : s.planeStride = (h * row).toUInt64)
    (hbs : s.batchStride = (c * (h * row)).toUInt64)
    (hss : s.sectionSize = some (if useSpan then (c * (h * row)).toUInt64
      else (alignUp (c * (h * row)) pageSize).toUInt64))
    (has : s.allocSize = some (alignUp (c * (h * row)) pageSize).toUInt64)
    (hShort : AsciiName s.shortName) (hShort1 : 1 ≤ s.shortName.toUTF8.size) (hShort7 : s.shortName.toUTF8.size ≤ 7)
    (hSym : AsciiName s.symbolName) (hSym1 : 1 ≤ s.symbolName.toUTF8.size) (hSym255 : s.symbolName.toUTF8.size ≤ 255)
    (h1 : 1 ≤ c) (h2 : 1 ≤ h) (h3 : 1 ≤ w) (hc : c ≤ maxU32Nat) (hh : h ≤ maxU32Nat) (hw : w ≤ maxU32Nat)
    (hRowGe : 2 * w ≤ row) (hAl : alignUp (c * (h * row)) pageSize ≤ maxSegmentVmSize) : SurfaceOk s := by
  have hRow : row ≤ h * row := Nat.le_mul_of_pos_left row h2
  have hPlane : h * row ≤ c * (h * row) := Nat.le_mul_of_pos_left (h * row) h1
  have hGe := Vane.Proofs.alignUp_ge (c * (h * row)) pageSize
  have hMod := alignUp_dvd_local (c * (h * row)) pageSize (by decide)
  have hMS : maxSegmentVmSize = 0x10000000 := rfl
  have hMU : maxU64Nat = 0xffffffffffffffff := rfl
  have hM32 : maxU32Nat = 0xffffffff := rfl
  have e1 : (1 : UInt32).toUInt64.toNat = 1 := rfl
  have hPg : pageSize.toUInt64.toNat = pageSize := rfl
  have eC := u32_toNat_of_le c hc
  have eH := u32_toNat_of_le h hh
  have eW := u32_toNat_of_le w hw
  have eRow := u64_toNat_of_le row (by omega)
  have ePlane := u64_toNat_of_le (h * row) (by omega)
  have eSpan := u64_toNat_of_le (c * (h * row)) (by omega)
  have eAl := u64_toNat_of_le (alignUp (c * (h * row)) pageSize) (by omega)
  have hSpan : (specSpan s).toNat = c * (h * row) := by
    simp only [specSpan, hn, hbs, e1, eSpan, Nat.one_mul]
  have hSect : (specSect s).toNat = c * (h * row) ∨ (specSect s).toNat = alignUp (c * (h * row)) pageSize := by
    unfold specSect
    rw [hss, Option.getD_some]
    cases useSpan
    · exact Or.inr eAl
    · exact Or.inl eSpan
  have hAlloc : (specAlloc s).toNat = alignUp (c * (h * row)) pageSize := by
    unfold specAlloc
    rw [has, Option.getD_some]
    exact eAl
  have hId := alignUp_id_of_dvd _ _ hMod
  have hne : ∀ n : Nat, 1 ≤ n → n ≤ maxU32Nat → n.toUInt32 ≠ 0 := fun n hn1 hn h0 => by
    have := u32_toNat_of_le n hn
    rw [h0] at this
    exact absurd this (by show (0 : Nat) ≠ n; omega)
  have hPos : 0 < c * (h * row) := Nat.mul_pos h1 (Nat.mul_pos h2 (by omega))
  exact {
    n_ne := by rw [hn]; decide
    channels_ne := by rw [hcs]; exact hne c h1 hc
    height_ne := by rw [hhs]; exact hne h h2 hh
    width_ne := by rw [hws]; exact hne w h3 hw
    row := by rw [hws, hrs, eW, eRow]; omega
    plane := by rw [hhs, hrs, hps, eH, eRow, ePlane]; exact Nat.le_refl _
    batch := by rw [hcs, hps, hbs, eC, ePlane, eSpan]; exact Nat.le_refl _
    span_pos := by rw [hn, hbs, eSpan, UInt32.toNat_one, Nat.one_mul]; exact hPos
    span_fits := by rw [hn, hbs, eSpan, UInt32.toNat_one, Nat.one_mul]; omega
    sect_ge := by rw [hSpan]; rcases hSect with h | h <;> rw [h] <;> omega
    align_fits := by rcases hSect with h | h <;> rw [h] <;> omega
    alloc_pos := by rw [hAlloc]; omega
    alloc_aligned := by rw [hAlloc]; exact hMod
    alloc_le := by rw [hAlloc]; exact hAl
    sect_le := by rw [hAlloc]; rcases hSect with h | h <;> rw [h] <;> omega
    short_ascii := hShort, short_pos := hShort1, short_le := hShort7
    sym_ascii := hSym, sym_pos := hSym1, sym_le := hSym255 }

/-- The surface `makeFp16Surface` builds satisfies `SurfaceOk` when its page-rounded span fits
    a 256 MiB segment. -/
theorem surfaceOk_fp16 (target : Target) (shortName symbolName : String) (dir : SurfaceDirection) (c h w : Nat)
    (hShort : AsciiName shortName) (hShort1 : 1 ≤ shortName.toUTF8.size) (hShort7 : shortName.toUTF8.size ≤ 7)
    (hSym : AsciiName symbolName) (hSym1 : 1 ≤ symbolName.toUTF8.size) (hSym255 : symbolName.toUTF8.size ≤ 255)
    (h1 : 1 ≤ c) (h2 : 1 ≤ h) (h3 : 1 ≤ w) (hc : c ≤ maxU32Nat) (hh : h ≤ maxU32Nat) (hw : w ≤ maxU32Nat)
    (hAl : alignUp (c * (h * alignUp (2 * w) dmaLineBytes)) pageSize ≤ maxSegmentVmSize) :
    SurfaceOk (fp16Surface target shortName symbolName dir c h w) :=
  surfaceOk_of_fields _ c h w (alignUp (2 * w) dmaLineBytes) target.profile.fvmlibUseSpanSize rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hShort hShort1 hShort7 hSym hSym1 hSym255 h1 h2 h3 hc hh hw
    (Vane.Proofs.alignUp_ge _ _) hAl

/-- The surfaces of a PE program: two to four, with distinct ASCII names of legal length, at
    least one input and exactly one output. -/
theorem peSurfSpecs_wf (op : PeOp) (d : TensorDims) :
    2 ≤ (peSurfSpecs op d).length ∧ (peSurfSpecs op d).length ≤ 4 ∧
    (∀ p ∈ peSurfSpecs op d, AsciiName p.short ∧ 1 ≤ p.short.toUTF8.size ∧ p.short.toUTF8.size ≤ 7 ∧
      AsciiName p.symbol ∧ 1 ≤ p.symbol.toUTF8.size ∧ p.symbol.toUTF8.size ≤ 255) ∧
    ((peSurfSpecs op d).map (·.short)).Nodup ∧ ((peSurfSpecs op d).map (·.symbol)).Nodup ∧
    1 ≤ (peSurfSpecs op d).countP (fun p => p.dir == .input) ∧
    (peSurfSpecs op d).countP (fun p => p.dir == .output) = 1 := by
  have hX : AsciiName "x" ∧ 1 ≤ "x".toUTF8.size ∧ "x".toUTF8.size ≤ 7 ∧ AsciiName "input_x" ∧
      1 ≤ "input_x".toUTF8.size ∧ "input_x".toUTF8.size ≤ 255 := by decide
  have hZ : AsciiName "z" ∧ 1 ≤ "z".toUTF8.size ∧ "z".toUTF8.size ≤ 7 ∧ AsciiName "input_z" ∧
      1 ≤ "input_z".toUTF8.size ∧ "input_z".toUTF8.size ≤ 255 := by decide
  have hY : AsciiName "y" ∧ 1 ≤ "y".toUTF8.size ∧ "y".toUTF8.size ≤ 7 ∧ AsciiName "output_y" ∧
      1 ≤ "output_y".toUTF8.size ∧ "output_y".toUTF8.size ≤ 255 := by decide
  cases op <;> simp (decide := true) [peSurfSpecs, hX, hY, hZ]

/-- **`emitHwx` succeeds on the PE program** `compilePe` builds for any op: the fp16 surfaces of
    `peSurfSpecs op d` (two or three), a 16 KiB constant section and a task stream of at most
    16 KiB, when every surface fits a 256 MiB segment and the surfaces plus `__TEXT` fit the
    512 MiB non-guard address space. -/
theorem emitHwx_pe_ok (target : Target) (td : TaskDesc) (op : PeOp) (d : TensorDims)
    (stream : TaskStream) (enc : EncodedTaskStream)
    (hOk : ∀ p ∈ peSurfSpecs op d, p.Ok)
    (hEnc : encodeTaskStream target stream = .ok enc)
    (hRec : 1 ≤ enc.recordCount ∧ enc.recordCount ≤ enc.recordLimit) (hSz : enc.bytes.size ≤ 0x4000)
    (hSeg : ∀ p ∈ peSurfSpecs op d, Vane.Spec.surfAlloc p.dims ≤ 0x10000000)
    (hVm : ((peSurfSpecs op d).map fun p => Vane.Spec.surfAlloc p.dims).sum + 0x8000 ≤ 0x20000000) :
    ∃ bs, emitHwx (programOfSpec (peProgramSpec target td
      ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray) stream) = .ok bs := by
  obtain ⟨hLen2, hLen4, hNames, hShort, hSym, hIn, hOut⟩ := peSurfSpecs_wf op d
  generalize peSurfSpecs op d = L at *
  have hSegEq : ∀ p : PeSurfSpec, Vane.Spec.surfAlloc p.dims =
      alignUp (p.dims.c * (p.dims.h * alignUp (2 * p.dims.w) dmaLineBytes)) pageSize := fun p => by
    rw [← Nat.mul_assoc]; rfl
  have hAllocEq : ∀ p ∈ L, (specAlloc (p.surface target)).toNat = Vane.Spec.surfAlloc p.dims := fun p hp => by
    have := hSeg p hp
    rw [hSegEq] at this ⊢
    exact u64_toNat_of_le _ (by unfold maxU64Nat; omega)
  have hSurfOk : ∀ p ∈ L, SurfaceOk (p.surface target) := fun p hp => by
    obtain ⟨h1, h2, h3, hc, hh, hw, _⟩ := hOk p hp
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hNames p hp
    exact surfaceOk_fp16 target _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 h1 h2 h3 hc hh hw (hSegEq p ▸ hSeg p hp)
  have hConstSz : (zeroBytes textConstBytes).size = 0x4000 := ba_size_zeroBytes _
  have hE2 := alignUp_lt_add enc.bytes.size 64 (by decide)
  have hT1 := alignUp_lt_add (alignUp enc.bytes.size 64 + 0x4000) 0x4000 (by decide)
  have hT2 := alignUp_dvd_local (alignUp enc.bytes.size 64 + 0x4000) 0x4000 (by decide)
  have hE3 := alignUp_dvd_local enc.bytes.size 64 (by decide)
  have hSize : (L.map (PeSurfSpec.surface target)).toArray.size = L.length := by simp
  refine emitHwx_ok _ enc hEnc hRec rfl rfl
    (by show 0 < (zeroBytes textConstBytes).size; rw [hConstSz]; decide) rfl rfl rfl rfl
    ⟨hSize ▸ hLen2, hSize ▸ hLen4⟩ ?_ (by simpa [programOfSpec, peProgramSpec, Function.comp_def, PeSurfSpec.surface, fp16Surface] using hShort)
    (by simpa [programOfSpec, peProgramSpec, Function.comp_def, PeSurfSpec.surface, fp16Surface] using hSym)
    (by simpa [programOfSpec, peProgramSpec, List.countP_map, Function.comp_def, PeSurfSpec.surface, fp16Surface]
      using hIn)
    (by simpa [programOfSpec, peProgramSpec, List.countP_map, Function.comp_def, PeSurfSpec.surface, fp16Surface]
      using hOut) ?_ ?_ ?_
  · intro i hi
    have hi' : i < L.length := hSize ▸ hi
    have hEl : (L.map (PeSurfSpec.surface target)).toArray[i]! = L[i].surface target := by simp [hi']
    exact hEl ▸ hSurfOk _ (List.getElem_mem hi')
  · intro s hs
    obtain rfl : "vane" = s := Option.some.inj hs
    exact ⟨by decide, by decide⟩
  · show alignUp enc.bytes.size 64 + (zeroBytes textConstBytes).size ≤ 0x10000000
    rw [hConstSz]
    omega
  · show alignUp (alignUp enc.bytes.size 64 + (zeroBytes textConstBytes).size) 0x4000 +
      ((L.map (PeSurfSpec.surface target)).toArray.toList.map fun s => (specAlloc s).toNat).sum ≤ 0x20000000
    have hSum : L.map ((fun s => (specAlloc s).toNat) ∘ PeSurfSpec.surface target) =
        L.map fun p => Vane.Spec.surfAlloc p.dims := List.map_congr_left fun p hp => hAllocEq p hp
    rw [hConstSz, List.toList_toArray, List.map_map, hSum]
    omega

end Vane.Proofs.Core
