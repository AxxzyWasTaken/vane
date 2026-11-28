import Vane.Proofs.C5HwxLayout

/-!
# Sub-Milestone C5b — Full HWX Container Roundtrip (`emitHwx` → `validateHwx` + `resolveBarTarget`)
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

-- ============================================================================
-- Part 6: `HwxLayout prog bs → validateHwx bs = .ok info` & `resolveBarTarget`
-- ============================================================================

/-- CPS composition predicate for `forIn` over `List.range' start len` where every iteration yields. -/
def ForInRangeYields {σ : Type} (f : Nat → σ → Except String (ForInStep σ))
    (start len : Nat) (s0 s1 : σ) : Prop :=
  ∀ (tail : List Nat) (s2 : σ),
    forIn (m := Except String) tail s1 f = .ok s2 →
    forIn (m := Except String) (List.range' start len ++ tail) s0 f = .ok s2

theorem forInRangeYields_zero {σ : Type} {f : Nat → σ → Except String (ForInStep σ)}
    (start : Nat) (s : σ) : ForInRangeYields f start 0 s s :=
  fun _ _ h => h

theorem forInRangeYields_one {σ : Type} {f : Nat → σ → Except String (ForInStep σ)}
    {i : Nat} {s0 s1 : σ} (h : f i s0 = .ok (.yield s1)) :
    ForInRangeYields f i 1 s0 s1 := by
  intro tail s2 h2
  simp only [List.range', List.cons_append, List.nil_append, List.forIn_cons, h, bind, Except.bind]
  exact h2

theorem forInRangeYields_append {σ : Type} {f : Nat → σ → Except String (ForInStep σ)}
    {start len1 len2 : Nat} {s0 s1 s2 : σ}
    (h1 : ForInRangeYields f start len1 s0 s1)
    (h2 : ForInRangeYields f (start + len1) len2 s1 s2) :
    ForInRangeYields f start (len1 + len2) s0 s2 := by
  intro tail s3 h3
  rw [← List.range'_append (s := start) (m := len1) (n := len2) (step := 1), Nat.one_mul, List.append_assoc]
  exact h1 _ _ (h2 _ _ h3)

theorem forInRangeYields_to_forIn {σ : Type} {f : Nat → σ → Except String (ForInStep σ)}
    {start len : Nat} {s0 s1 : σ} (h : ForInRangeYields f start len s0 s1) :
    forIn (m := Except String) (List.range' start len) s0 f = .ok s1 := by
  simpa using h [] s1 rfl

theorem forInRangeYields_ind {σ : Type} {f : Nat → σ → Except String (ForInStep σ)}
    (start len : Nat) (inv : Nat → σ → Prop) {s0 : σ}
    (h0 : inv 0 s0)
    (hStep : ∀ k s, k < len → inv k s → ∃ s', f (start + k) s = .ok (.yield s') ∧ inv (k + 1) s') :
    ∃ sF, ForInRangeYields f start len s0 sF ∧ inv len sF := by
  have hAux : ∀ (n : Nat), n ≤ len → ∃ sN, ForInRangeYields f start n s0 sN ∧ inv n sN := by
    intro n; induction n with
    | zero => intro _; exact ⟨s0, forInRangeYields_zero start s0, h0⟩
    | succ k ih =>
      intro hk
      obtain ⟨sK, hY, hInvK⟩ := ih (by omega)
      obtain ⟨sK1, hF, hInvK1⟩ := hStep k sK (by omega) hInvK
      exact ⟨sK1, forInRangeYields_append hY (forInRangeYields_one hF), hInvK1⟩
  exact hAux len (Nat.le_refl _)

theorem except_bind_ok_intro {α β : Type} {m : Except String α} {a : α}
    {f : α → Except String β} {b : β}
    (hm : m = .ok a) (hf : f a = .ok b) : (m >>= f) = .ok b := by
  rw [hm]; exact hf

theorem chunkAt_readFixedAscii {bs chunk : ByteArray} {off p width : Nat} {s lbl : String}
    (hC : ChunkAt bs off chunk) (hp : p + width ≤ chunk.size)
    (hOk : readFixedAscii chunk p width lbl = .ok s) :
    readFixedAscii bs (off + p) width lbl = .ok s := by
  unfold readFixedAscii at hOk ⊢
  have hB1 : ¬ (p + width > chunk.size) := by omega
  have hB2 : ¬ (off + p + width > bs.size) := by have := hC.1; omega
  simp only [hB1, hB2, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hOk ⊢
  obtain ⟨nulPos, hLoopC, hPost⟩ := except_bind_ok_elim hOk
  have hLoopBs : ∀ (l st : Nat), st + l ≤ width → ∀ (np0 npF : Option Nat),
      forIn (m := Except String) (List.range' st l) np0 (fun i np => do
        match np with
        | none =>
          if chunk.get! (p + i) == 0 then pure (.yield (some i))
          else if chunk.get! (p + i) ≥ 0x80 then
            throw s!"{lbl}: non-ASCII byte {toHex (chunk.get! (p + i)).toNat} at offset {p + i}"
            pure (.yield np)
          else pure (.yield np)
        | some _ =>
          if chunk.get! (p + i) != 0 then
            throw s!"{lbl}: non-zero padding byte {toHex (chunk.get! (p + i)).toNat} after NUL at offset {p + i}"
            pure (.yield np)
          else pure (.yield np)) = .ok npF →
      forIn (m := Except String) (List.range' st l) np0 (fun i np => do
        match np with
        | none =>
          if bs.get! (off + p + i) == 0 then pure (.yield (some i))
          else if bs.get! (off + p + i) ≥ 0x80 then
            throw s!"{lbl}: non-ASCII byte {toHex (bs.get! (off + p + i)).toNat} at offset {off + p + i}"
            pure (.yield np)
          else pure (.yield np)
        | some _ =>
          if bs.get! (off + p + i) != 0 then
            throw s!"{lbl}: non-zero padding byte {toHex (bs.get! (off + p + i)).toNat} after NUL at offset {off + p + i}"
            pure (.yield np)
          else pure (.yield np)) = .ok npF := by
    intro l; induction l with
    | zero => intro _ _ _ _ h; exact h
    | succ l' ih =>
      intro st hB np0 npF hL
      have hByte : bs.get! (off + p + st) = chunk.get! (p + st) := by
        rw [Nat.add_assoc]; exact hC.2 (p + st) (by omega)
      simp only [List.range', List.forIn_cons] at hL ⊢
      rw [hByte]
      cases np0 with
      | none =>
        dsimp only at hL ⊢
        by_cases h0 : (chunk.get! (p + st) == 0) = true
        · simp only [h0, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL ⊢
          exact ih (st + 1) (by omega) (some st) npF hL
        · have h0F := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte] at hL ⊢
          by_cases h80 : chunk.get! (p + st) ≥ 0x80
          · simp only [h80, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL; cases hL
          · simp only [h80, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL ⊢
            exact ih (st + 1) (by omega) none npF hL
      | some k =>
        dsimp only at hL ⊢
        by_cases hnz : (chunk.get! (p + st) != 0) = true
        · simp only [hnz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL; cases hL
        · have hnzF := Bool.eq_false_iff.mpr hnz
          simp only [hnzF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL ⊢
          exact ih (st + 1) (by omega) (some k) npF hL
  have hLoopLen : ∀ (l st : Nat), st + l ≤ width → ∀ (np0 npF : Option Nat),
      (∀ k, np0 = some k → k < width) →
      forIn (m := Except String) (List.range' st l) np0 (fun i np => do
        match np with
        | none =>
          if chunk.get! (p + i) == 0 then pure (.yield (some i))
          else if chunk.get! (p + i) ≥ 0x80 then
            throw s!"{lbl}: non-ASCII byte {toHex (chunk.get! (p + i)).toNat} at offset {p + i}"
            pure (.yield np)
          else pure (.yield np)
        | some _ =>
          if chunk.get! (p + i) != 0 then
            throw s!"{lbl}: non-zero padding byte {toHex (chunk.get! (p + i)).toNat} after NUL at offset {p + i}"
            pure (.yield np)
          else pure (.yield np)) = .ok npF →
      ∀ k, npF = some k → k < width := by
    intro l; induction l with
    | zero =>
      intro st _ np0 npF h0 hL k hk
      simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL; exact h0 k hk
    | succ l' ih =>
      intro st hB np0 npF h0 hL k hk
      simp only [List.range', List.forIn_cons] at hL
      cases np0 with
      | none =>
        dsimp only at hL
        by_cases hz : (chunk.get! (p + st) == 0) = true
        · simp only [hz, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL
          exact ih (st + 1) (by omega) (some st) npF (fun _ h => by cases h; omega) hL k hk
        · have hzF := Bool.eq_false_iff.mpr hz
          simp only [hzF, Bool.false_eq_true, ↓reduceIte] at hL
          by_cases h80 : chunk.get! (p + st) ≥ 0x80
          · simp only [h80, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL; cases hL
          · simp only [h80, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL
            exact ih (st + 1) (by omega) none npF (fun _ h => by cases h) hL k hk
      | some m =>
        dsimp only at hL
        by_cases hnz : (chunk.get! (p + st) != 0) = true
        · simp only [hnz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL; cases hL
        · have hnzF := Bool.eq_false_iff.mpr hnz
          simp only [hnzF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL
          exact ih (st + 1) (by omega) (some m) npF h0 hL k hk
  have hLoopOk := hLoopBs width 0 (by omega) none nulPos hLoopC
  have hNulLt := hLoopLen width 0 (by omega) none nulPos (fun _ h => by cases h) hLoopC
  refine except_bind_ok_intro hLoopOk ?_
  cases nulPos with
  | none =>
    simp only [throw, throwThe, MonadExceptOf.throw] at hPost
    cases hPost
  | some len =>
    dsimp only at hPost ⊢
    have hLenLt : len < width := hNulLt len rfl
    have hExtEq : bs.extract (off + p) (off + p + len) = chunk.extract p (p + len) := by
      apply ba_ext_get!
      · rw [ByteArray.size_extract, ByteArray.size_extract]; have := hC.1; omega
      · intro i hi
        rw [ByteArray.size_extract] at hi
        have h1 : off + p + len ≤ bs.size := by have := hC.1; omega
        have h2 : p + len ≤ chunk.size := by omega
        rw [ba_get!_extract bs (off + p) (off + p + len) i h1 (by omega),
            ba_get!_extract chunk p (p + len) i h2 (by omega), Nat.add_assoc]
        exact hC.2 (p + i) (by omega)
    rw [hExtEq]; exact hPost

theorem chunkAt_readCString_of_ok {bs chunk : ByteArray} {off p : Nat} {s : String} {len : Nat} {lbl : String}
    (hC : ChunkAt bs off chunk) (hp : p ≤ chunk.size)
    (hOk : readCString chunk p chunk.size lbl = .ok (s, len)) :
    readCString bs (off + p) (off + chunk.size) lbl = .ok (s, len) := by
  unfold readCString at hOk ⊢
  have hB1 : (decide (chunk.size > chunk.size) || decide (p > chunk.size)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hB2 : (decide (off + chunk.size > bs.size) || decide (off + p > off + chunk.size)) = false := by
    have := hC.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hB1, hB2, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  obtain ⟨⟨found, iEnd⟩, hLoopC, hPost⟩ := except_bind_ok_elim hOk
  let bodyC : Unit → Option Nat × Nat → Except String (ForInStep (Option Nat × Nat)) :=
    fun _ (f, i) =>
      if (decide (i < chunk.size) && f.isNone) = true then
        let b := chunk.get! i
        if b == 0 then pure (.yield (some (i - p), i + 1))
        else if b ≥ 0x80 then (throw s!"{lbl}: non-ASCII byte {toHex b.toNat} at offset {i}" >>= fun (_ : PUnit) => pure (.yield (f, i + 1)))
        else pure (.yield (f, i + 1))
      else pure (.done (f, i))
  let bodyB : Unit → Option Nat × Nat → Except String (ForInStep (Option Nat × Nat)) :=
    fun _ (f, i) =>
      if (decide (i < off + chunk.size) && f.isNone) = true then
        let b := bs.get! i
        if b == 0 then pure (.yield (some (i - (off + p)), i + 1))
        else if b ≥ 0x80 then (throw s!"{lbl}: non-ASCII byte {toHex b.toNat} at offset {i}" >>= fun (_ : PUnit) => pure (.yield (f, i + 1)))
        else pure (.yield (f, i + 1))
      else pure (.done (f, i))
  have hSim : ∀ (rem i : Nat) (f fF : Option Nat) (iF : Nat),
      p ≤ i → i ≤ chunk.size → chunk.size - i = rem →
      (∀ k, f = some k → p + k ≤ chunk.size) →
      Lean.Loop.forIn (m := Except String) Lean.Loop.mk (f, i) bodyC = .ok (fF, iF) →
      Lean.Loop.forIn (m := Except String) Lean.Loop.mk (f, off + i) bodyB = .ok (fF, off + iF) ∧
        (∀ k, fF = some k → p + k ≤ chunk.size) := by
    intro rem; induction rem with
    | zero =>
      intro i f fF iF hpi hic hrem hf hL
      have hiEq : i = chunk.size := by omega
      subst hiEq
      rw [Lean.Loop.forIn_eq_of_monadTail] at hL ⊢
      simp only [bodyC, bodyB, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hL ⊢
      obtain ⟨rfl, rfl⟩ := hL
      exact ⟨⟨rfl, rfl⟩, hf⟩
    | succ r ih =>
      intro i f fF iF hpi hic hrem hf hL
      rw [Lean.Loop.forIn_eq_of_monadTail] at hL ⊢
      cases f with
      | some k =>
        simp only [bodyC, bodyB, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hL ⊢
        obtain ⟨rfl, rfl⟩ := hL
        exact ⟨⟨rfl, rfl⟩, hf⟩
      | none =>
        have hLt1 : i < chunk.size := by omega
        have hLt2 : off + i < off + chunk.size := by omega
        have hByte : bs.get! (off + i) = chunk.get! i := hC.2 i hLt1
        have hSub : off + i - (off + p) = i - p := by omega
        have hInc : off + i + 1 = off + (i + 1) := by omega
        simp only [bodyC, bodyB, Option.isNone_none, Bool.and_true, decide_eq_true_eq,
          hLt1, hLt2, ↓reduceIte, hByte, hSub] at hL ⊢
        by_cases h0 : (chunk.get! i == 0) = true
        · simp only [h0, ↓reduceIte, bind, Except.bind, pure, Except.pure, hInc] at hL ⊢
          exact ih (i + 1) (some (i - p)) fF iF (by omega) (by omega) (by omega) (fun _ h => by cases h; omega) hL
        · have h0F := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte] at hL ⊢
          by_cases h80 : chunk.get! i ≥ 0x80
          · simp only [h80, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL; cases hL
          · simp only [h80, ↓reduceIte, bind, Except.bind, pure, Except.pure, hInc] at hL ⊢
            exact ih (i + 1) none fF iF (by omega) (by omega) (by omega) (fun _ h => by cases h) hL
  obtain ⟨hLoopB, hFoundB⟩ := hSim (chunk.size - p) p none found iEnd (Nat.le_refl _) hp rfl
    (fun _ h => by cases h) hLoopC
  have hLoopB' : forIn (m := Except String) (ρ := Lean.Loop) Lean.Loop.mk (none, off + p) bodyB = .ok (found, off + iEnd) := hLoopB
  change (forIn (m := Except String) (ρ := Lean.Loop) Lean.Loop.mk (none, off + p) bodyB >>= _) = _
  rw [hLoopB']
  dsimp only [bind, Except.bind] at hPost ⊢
  cases found with
  | none => cases hPost
  | some l =>
    have hLe : p + l ≤ chunk.size := hFoundB l rfl
    have hExtEq : bs.extract (off + p) (off + p + l) = chunk.extract p (p + l) := by
      apply ba_ext_get!
      · rw [ByteArray.size_extract, ByteArray.size_extract]; have := hC.1; omega
      · intro j hj
        rw [ByteArray.size_extract] at hj
        have h1 : off + p + l ≤ bs.size := by have := hC.1; omega
        rw [ba_get!_extract bs (off + p) (off + p + l) j h1 (by omega),
            ba_get!_extract chunk p (p + l) j hLe (by omega), Nat.add_assoc]
        exact hC.2 (p + j) (by omega)
    dsimp only at hPost ⊢
    rw [hExtEq]; exact hPost

/-- §6 symbol-table validation loop (`for si in [:nsyms]`) + surface-symbol lookup (`for surf in validatedSurfaces`). -/
theorem validateHwx_symtab_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (allSections : Array SectionInfo)
    (validatedSurfaces : Array ValidatedSurface)
    (hAllSecSz : allSections.size = (if prog.scratch.isSome then 1 else 0) + 2 +
      (if prog.kernel.isSome then 1 else 0) + prog.surfaces.size)
    (hAllSecSurf : ∀ i, i < prog.surfaces.size →
      allSections[L.surfOrdinals[i]! - 1]!.addr = L.surfVmAddrs[i]! ∧
      allSections[L.surfOrdinals[i]! - 1]!.size = L.sectSizes[i]!)
    (hValSurfSz : validatedSurfaces.size = prog.surfaces.size)
    (hValSurfAt : ∀ i, i < prog.surfaces.size →
      validatedSurfaces[i]!.shortName = prog.surfaces[i]!.shortName ∧
      validatedSurfaces[i]!.sect.ordinal = L.surfOrdinals[i]! ∧
      validatedSurfaces[i]!.sect.addr = L.surfVmAddrs[i]!) :
    let prof := prog.target.profile
    let symoff := L.symoff.toUInt32
    let nsyms := prog.surfaces.size.toUInt32
    let stroff := L.stroff.toUInt32
    let strsize := L.strtab.size.toUInt32
    (do
      let firstStrByte ← readU8 bs stroff.toNat
      if firstStrByte != 0 then
        throw s!"string table byte at stroff ({toHex stroff.toNat}) must be 0x00"
      let strEnd := stroff.toNat + strsize.toNat
      let mut symMap : Array (String × UInt8 × UInt8 × UInt64) := #[]
      let mut seenSymNames : Array String := #[]
      for si in [:nsyms.toNat] do
        let eOff := symoff.toNat + si * 16
        let nStrx ← readU32LE bs eOff
        let nType ← readU8 bs (eOff + 4)
        let nSect ← readU8 bs (eOff + 5)
        let nValue ← readU64LE bs (eOff + 8)
        if nStrx >= strsize then
          throw s!"symbol {si}: n_strx {nStrx} >= strsize {strsize}"
        let (name, len) ← readCString bs (stroff.toNat + nStrx.toNat) strEnd s!"symbol {si}"
        if len < 1 || len > 255 then
          throw s!"symbol {si}: string length {len} not in 1..255"
        if seenSymNames.contains name then
          throw s!"duplicate symbol name '{name}'"
        seenSymNames := seenSymNames.push name
        if (nType &&& 0xfe) == 0x0e then
          if nSect == 0 || nSect.toNat > allSections.size then
            throw s!"symbol '{name}': n_sect {nSect} out of range 1..{allSections.size}"
          let sec := allSections[nSect.toNat - 1]!
          let secEnd ← addU64 sec.addr sec.size s!"symbol '{name}' section end"
          let inRange :=
            if prof.allowEndSymbolValue then
              sec.addr <= nValue && nValue <= secEnd
            else
              sec.addr <= nValue && nValue < secEnd
          if !inRange then
            throw s!"symbol '{name}': n_value {toHex nValue.toNat} outside section {nSect}"
        else if prof.allowStabSymbols && (nType == 0x20 || nType == 0x80) then
          if nSect != 0 || nValue != 0 then
            throw s!"{prof.name} stab symbol '{name}' must have n_sect=0 and n_value=0"
        else
          throw s!"symbol '{name}': invalid n_type {toHex nType.toNat}"
        symMap := symMap.push (name, nType, nSect, nValue)
      for surf in validatedSurfaces do
        match symMap.find? (fun (nm, _, _, _) => nm == surf.shortName) with
        | none => throw s!"surface short_name '{surf.shortName}' missing from symbol table"
        | some (_, nType, nSect, nVal) =>
          if (nType &&& 0xfe) != 0x0e || nSect.toNat != surf.sect.ordinal || nVal != surf.sect.addr then
            throw s!"surface symbol '{surf.shortName}' does not match section ordinal {surf.sect.ordinal} and addr {toHex surf.sect.addr.toNat}"
      pure () : Except String Unit) = .ok () := by
  have hSurfCnt := L.hSurfCnt
  have hOffs := L.hOffsets
  have hPay := L.hPayloads
  have hBsMax : bs.size ≤ maxFileSize := hOffs.2.2.2.2.2.2.2.2.1
  have hBsSz : bs.size = L.stroff + L.strtab.size := hOffs.2.2.2.2.2.2.2.1
  have hStroffEq : L.stroff = L.symoff + prog.surfaces.size * 16 := hOffs.2.2.2.2.2.2.1
  have hStrPos : 1 ≤ L.strtab.size := hOffs.2.2.2.2.2.2.2.2.2.2.1
  have hStrMax : L.strtab.size ≤ maxStrtabSize := hOffs.2.2.2.2.2.2.2.2.2.2.2.1
  have hStr0 : L.strtab.get! 0 = 0 := hOffs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStrAt := hOffs.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCStr := hPay.2.2.2.2.2
  have hSymOffN : L.symoff.toUInt32.toNat = L.symoff := u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hStrOffN : L.stroff.toUInt32.toNat = L.stroff := u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hStrSzN : L.strtab.size.toUInt32.toNat = L.strtab.size := u32_toNat_of_le _ (by unfold maxStrtabSize maxU32Nat at *; omega)
  have hNSymsN : prog.surfaces.size.toUInt32.toNat = prog.surfaces.size := u32_toNat_of_le _ (by unfold maxU32Nat; omega)
  have hFirstByte : readU8 bs L.stroff = .ok 0 := by
    have h1 := chunkAt_readU8 hCStr (p := 0) (by omega)
    simp only [Nat.add_zero] at h1; rw [h1]
    unfold readU8; simp [show ¬ (0 ≥ L.strtab.size) by omega, hStr0, pure, Except.pure]
  -- Walk the symbol loop with an explicit invariant on `(symMap, seenSymNames)`
  dsimp only
  simp only [hStrOffN, hFirstByte, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hNSymsN, hStrSzN, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, bind, Except.bind]
  have hLoop : ∃ (symMap : Array (String × UInt8 × UInt8 × UInt64)) (seen : Array String),
      forIn (m := Except String) (List.range' 0 prog.surfaces.size)
        ((#[] : Array (String × UInt8 × UInt8 × UInt64)), (#[] : Array String)) (fun si p => do
          let eOff := L.symoff.toUInt32.toNat + si * 16
          let nStrx ← readU32LE bs eOff
          let nType ← readU8 bs (eOff + 4)
          let nSect ← readU8 bs (eOff + 5)
          let nValue ← readU64LE bs (eOff + 8)
          if nStrx >= L.strtab.size.toUInt32 then
            throw s!"symbol {si}: n_strx {nStrx} >= strsize {L.strtab.size.toUInt32}"
          let (name, len) ← readCString bs (L.stroff + nStrx.toNat) (L.stroff + L.strtab.size) s!"symbol {si}"
          if len < 1 || len > 255 then
            throw s!"symbol {si}: string length {len} not in 1..255"
          if p.2.contains name then
            throw s!"duplicate symbol name '{name}'"
          let seenSymNames := p.2.push name
          if (nType &&& 0xfe) == 0x0e then
            if nSect == 0 || nSect.toNat > allSections.size then
              throw s!"symbol '{name}': n_sect {nSect} out of range 1..{allSections.size}"
            let sec := allSections[nSect.toNat - 1]!
            let secEnd ← addU64 sec.addr sec.size s!"symbol '{name}' section end"
            let inRange :=
              if prog.target.profile.allowEndSymbolValue then
                sec.addr <= nValue && nValue <= secEnd
              else
                sec.addr <= nValue && nValue < secEnd
            if !inRange then
              throw s!"symbol '{name}': n_value {toHex nValue.toNat} outside section {nSect}"
          else if prog.target.profile.allowStabSymbols && (nType == 0x20 || nType == 0x80) then
            if nSect != 0 || nValue != 0 then
              throw s!"{prog.target.profile.name} stab symbol '{name}' must have n_sect=0 and n_value=0"
          else
            throw s!"symbol '{name}': invalid n_type {toHex nType.toNat}"
          pure (.yield (p.1.push (name, nType, nSect, nValue), seenSymNames))) = .ok (symMap, seen) ∧
      symMap.size = prog.surfaces.size ∧
      ∀ i, i < prog.surfaces.size →
        symMap[i]! = (prog.surfaces[i]!.shortName, 0x0f, L.surfOrdinals[i]!.toUInt8, L.surfVmAddrs[i]!) := by
    let inv : Nat → (Array (String × UInt8 × UInt8 × UInt64) × Array String) → Prop :=
      fun k p =>
        p.1.size = k ∧ p.2.size = k ∧
        (∀ i, i < k → p.1[i]! = (prog.surfaces[i]!.shortName, 0x0f, L.surfOrdinals[i]!.toUInt8, L.surfVmAddrs[i]!)) ∧
        (∀ i, i < k → p.2[i]! = prog.surfaces[i]!.shortName)
    obtain ⟨⟨smF, seF⟩, hY, hInvF⟩ := forInRangeYields_ind
      (f := fun si p => do
          let eOff := L.symoff.toUInt32.toNat + si * 16
          let nStrx ← readU32LE bs eOff
          let nType ← readU8 bs (eOff + 4)
          let nSect ← readU8 bs (eOff + 5)
          let nValue ← readU64LE bs (eOff + 8)
          if nStrx >= L.strtab.size.toUInt32 then
            throw s!"symbol {si}: n_strx {nStrx} >= strsize {L.strtab.size.toUInt32}"
          let (name, len) ← readCString bs (L.stroff + nStrx.toNat) (L.stroff + L.strtab.size) s!"symbol {si}"
          if len < 1 || len > 255 then
            throw s!"symbol {si}: string length {len} not in 1..255"
          if p.2.contains name then
            throw s!"duplicate symbol name '{name}'"
          let seenSymNames := p.2.push name
          if (nType &&& 0xfe) == 0x0e then
            if nSect == 0 || nSect.toNat > allSections.size then
              throw s!"symbol '{name}': n_sect {nSect} out of range 1..{allSections.size}"
            let sec := allSections[nSect.toNat - 1]!
            let secEnd ← addU64 sec.addr sec.size s!"symbol '{name}' section end"
            let inRange :=
              if prog.target.profile.allowEndSymbolValue then
                sec.addr <= nValue && nValue <= secEnd
              else
                sec.addr <= nValue && nValue < secEnd
            if !inRange then
              throw s!"symbol '{name}': n_value {toHex nValue.toNat} outside section {nSect}"
          else if prog.target.profile.allowStabSymbols && (nType == 0x20 || nType == 0x80) then
            if nSect != 0 || nValue != 0 then
              throw s!"{prog.target.profile.name} stab symbol '{name}' must have n_sect=0 and n_value=0"
          else
            throw s!"symbol '{name}': invalid n_type {toHex nType.toNat}"
          pure (.yield (p.1.push (name, nType, nSect, nValue), seenSymNames)))
      0 prog.surfaces.size inv
      (s0 := ((#[] : Array (String × UInt8 × UInt8 × UInt64)), (#[] : Array String)))
      ⟨rfl, rfl, fun _ h => by omega, fun _ h => by omega⟩ (by
        intro si ⟨sm, se⟩ hsi ⟨hSmSz, hSeSz, hSmAt, hSeAt⟩
        simp only [Nat.zero_add]
        have hSymR := hPay.2.2.2.2.1 si hsi
        have hStrI := hStrAt si hsi
        have hTensSpec := buildTensorDescriptor_spec _ _ _ _ _ _ _ _ _ _ _ (L.hTensorDescCmds si hsi)
        have hSnLen : 1 ≤ prog.surfaces[si]!.shortName.toUTF8.size ∧ prog.surfaces[si]!.shortName.toUTF8.size ≤ 7 :=
          ⟨hTensSpec.2.2.2.2.2.1, hTensSpec.2.2.2.2.2.2.1⟩
        have hSnVal := hTensSpec.2.2.2.2.2.2.2.1
        have hStrxN : L.strOffsets[si]!.toUInt32.toNat = L.strOffsets[si]! :=
          u32_toNat_of_le _ (by unfold maxStrtabSize maxU32Nat at *; omega)
        have hStrxLt : ¬ (L.strOffsets[si]!.toUInt32 ≥ L.strtab.size.toUInt32) := by
          intro hGe
          have : L.strOffsets[si]!.toUInt32.toNat ≥ L.strtab.size.toUInt32.toNat := hGe
          omega
        have hReadCS : readCString bs (L.stroff + L.strOffsets[si]!) (L.stroff + L.strtab.size) s!"symbol {si}" =
            .ok (prog.surfaces[si]!.shortName, prog.surfaces[si]!.shortName.toUTF8.size) :=
          chunkAt_readCString_of_valid hCStr hStrI.2.1 hSnVal hStrI.2.2.1 hStrI.2.2.2
        have hNotSeen : se.contains prog.surfaces[si]!.shortName = false := by
          rw [array_contains_eq_false_iff]
          intro j hj
          rw [hSeSz] at hj
          rw [hSeAt j hj]
          exact L.hSurfShortNodup j si hj hsi
        have hOrdEq := (L.hSurfVmBase si hsi).2
        have hOrdBounds : 1 ≤ L.surfOrdinals[si]! ∧ L.surfOrdinals[si]! ≤ allSections.size := by
          rw [hOrdEq, hAllSecSz]
          cases prog.scratch.isSome <;> cases prog.kernel.isSome <;> simp <;> omega
        have hOrdU8 : L.surfOrdinals[si]!.toUInt8.toNat = L.surfOrdinals[si]! :=
          u8_toNat_of_lt _ (by rw [hOrdEq]; cases prog.scratch.isSome <;> cases prog.kernel.isSome <;> simp <;> omega)
        have hOrdNe0 : (L.surfOrdinals[si]!.toUInt8 == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h0
          have h1 : L.surfOrdinals[si]!.toUInt8.toNat = 0 := congrArg UInt8.toNat h0
          rw [hOrdU8] at h1; have := hOrdBounds.1; omega
        have hSecInfo := hAllSecSurf si hsi
        have hSurfV := L.hSurfValid si hsi
        have hAddrSum : (L.surfVmAddrs[si]!).toNat + (L.sectSizes[si]!).toNat ≤ maxU64Nat := by
          have hVmEq := (L.hSurfVmBase si hsi).1
          have hTVm := L.hTextVm
          have hNG := L.hNonGuardVm
          have hTot := L.hTotalSurfVm
          have hPreLe : ((List.range' 0 si).map (fun j => L.allocSizes[j]!.toNat)).sum + L.allocSizes[si]!.toNat ≤
              L.totalSurfVmSize := by
            rw [hTot]
            have hSplit : List.range' 0 prog.surfaces.size =
                List.range' 0 si ++ [si] ++ List.range' (si + 1) (prog.surfaces.size - (si + 1)) := by
              have h1 := List.range'_append (s := 0) (m := si) (n := 1 + (prog.surfaces.size - (si + 1))) (step := 1)
              have h2 := List.range'_append (s := si) (m := 1) (n := prog.surfaces.size - (si + 1)) (step := 1)
              have heq : si + (1 + (prog.surfaces.size - (si + 1))) = prog.surfaces.size := by omega
              simp only [Nat.one_mul, Nat.zero_add, heq] at h1 h2
              rw [← h1, ← h2, List.append_assoc]; rfl
            rw [hSplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
          have hSectLe : L.sectSizes[si]!.toNat ≤ L.allocSizes[si]!.toNat := hSurfV.2.2.2.2.2.2.2.2.2.2.1
          have hNGMax : maxTotalNonGuardVmSize = 512 * 1024 * 1024 := rfl
          unfold pageSize maxU64Nat at *; omega
        have hSpanPos : 0 < L.sectSizes[si]!.toNat := by
          have hSpNe : L.spans[si]! ≠ 0 := hSurfV.2.2.2.2.2.2.2.2.1
          have hSpLe : L.spans[si]!.toNat ≤ L.sectSizes[si]!.toNat := hSurfV.2.2.2.2.2.2.2.2.2.1
          have hSpP : 0 < L.spans[si]!.toNat := by
            by_cases h0 : L.spans[si]!.toNat = 0
            · exact absurd (UInt64.toNat_inj.mp h0) hSpNe
            · omega
          omega
        have hAddSec := addU64_ok_of_le allSections[L.surfOrdinals[si]! - 1]!.addr
          allSections[L.surfOrdinals[si]! - 1]!.size s!"symbol '{prog.surfaces[si]!.shortName}' section end"
          (by rw [hSecInfo.1, hSecInfo.2]; exact hAddrSum)
        have hEndNat : (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size).toNat =
            allSections[L.surfOrdinals[si]! - 1]!.addr.toNat + allSections[L.surfOrdinals[si]! - 1]!.size.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; rw [hSecInfo.1, hSecInfo.2]; unfold maxU64Nat at hAddrSum; omega
        have hInR : (if prog.target.profile.allowEndSymbolValue then
              allSections[L.surfOrdinals[si]! - 1]!.addr ≤ L.surfVmAddrs[si]! && L.surfVmAddrs[si]! ≤ (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size)
            else
              allSections[L.surfOrdinals[si]! - 1]!.addr ≤ L.surfVmAddrs[si]! && L.surfVmAddrs[si]! < (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size)) = true := by
          have hLe1 : allSections[L.surfOrdinals[si]! - 1]!.addr ≤ L.surfVmAddrs[si]! := by
            rw [hSecInfo.1]; exact Nat.le_refl _
          have hLt2 : L.surfVmAddrs[si]! < (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size) := by
            change L.surfVmAddrs[si]!.toNat < (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size).toNat
            rw [hEndNat, hSecInfo.1, hSecInfo.2]; omega
          have hLe2 : L.surfVmAddrs[si]! ≤ (allSections[L.surfOrdinals[si]! - 1]!.addr + allSections[L.surfOrdinals[si]! - 1]!.size) := Nat.le_of_lt hLt2
          cases prog.target.profile.allowEndSymbolValue <;> simp [hLe1, hLt2, hLe2]
        dsimp only at hSmSz hSeSz hSmAt hSeAt
        refine ⟨(sm.push (prog.surfaces[si]!.shortName, 0x0f, L.surfOrdinals[si]!.toUInt8, L.surfVmAddrs[si]!),
                 se.push prog.surfaces[si]!.shortName), ?_, ?_⟩
        · simp only [hSymOffN, hSymR.1, hSymR.2.1, hSymR.2.2.1, hSymR.2.2.2, hStrxLt, hStrxN, hReadCS,
            show (decide (prog.surfaces[si]!.shortName.toUTF8.size < 1) || decide (prog.surfaces[si]!.shortName.toUTF8.size > 255)) = false by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
            hNotSeen, show ((0x0f : UInt8) &&& 0xfe) == 0x0e from rfl,
            hOrdNe0, hOrdU8, show ¬ (L.surfOrdinals[si]! > allSections.size) by omega,
            hAddSec, hInR, decide_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, pure, Except.pure]
        · refine ⟨by rw [Array.size_push, hSmSz], by rw [Array.size_push, hSeSz], ?_, ?_⟩
          · intro j hj
            by_cases heq : j = si
            · subst heq; rw [← hSmSz]; exact array_get!_push_eq sm _
            · rw [array_get!_push_lt sm _ j (by omega)]; exact hSmAt j (by omega)
          · intro j hj
            by_cases heq : j = si
            · subst heq; rw [← hSeSz]; exact array_get!_push_eq se _
            · rw [array_get!_push_lt se _ j (by omega)]; exact hSeAt j (by omega))
    exact ⟨smF, seF, forInRangeYields_to_forIn hY, hInvF.1, hInvF.2.2.1⟩
  obtain ⟨symMap, seen, hSymLoop, hSmSz, hSmAt⟩ := hLoop
  exact except_bind_ok_intro hSymLoop (by
  -- Now walk `for surf in validatedSurfaces`
  have hFindSym : ∀ i, i < prog.surfaces.size →
      symMap.find? (fun p => p.1 == prog.surfaces[i]!.shortName) =
        some (prog.surfaces[i]!.shortName, 0x0f, L.surfOrdinals[i]!.toUInt8, L.surfVmAddrs[i]!) := by
    intro i hi
    rw [← Array.find?_toList]
    have hAux : ∀ (len start : Nat), start + len ≤ symMap.size →
        i ≥ start → i < start + len →
        (symMap.toList.drop start).find? (fun p => p.1 == prog.surfaces[i]!.shortName) =
          some (prog.surfaces[i]!.shortName, 0x0f, L.surfOrdinals[i]!.toUInt8, L.surfVmAddrs[i]!) := by
      intro len; induction len with
      | zero => intro _ _ h1 h2; omega
      | succ l ih =>
        intro start hB h1 h2
        have hLt : start < symMap.toList.length := by simp; omega
        rw [List.drop_eq_getElem_cons hLt, List.find?_cons]
        have hGet : symMap.toList[start]'hLt = symMap[start]! := by
          rw [getElem!_pos symMap start (by omega)]; rfl
        rw [hGet, hSmAt start (by omega)]
        by_cases heq : start = i
        · subst heq; simp
        · have hNe : (prog.surfaces[start]!.shortName == prog.surfaces[i]!.shortName) = false := by
            rw [beq_eq_false_iff_ne]
            exact L.hSurfShortNodup start i (by omega) hi
          simp only [hNe]; exact ih (start + 1) (by omega) (by omega) (by omega)
    simpa using hAux prog.surfaces.size 0 (by omega) (Nat.zero_le _) (by omega)
  have hSurfLoop : ∀ (len start : Nat), start + len = validatedSurfaces.size →
      forIn (m := Except String) (validatedSurfaces.toList.drop start) () (fun surf _ => do
        match symMap.find? (fun (nm, _, _, _) => nm == surf.shortName) with
        | none => throw s!"surface short_name '{surf.shortName}' missing from symbol table"
        | some (_, nType, nSect, nVal) =>
          if (nType &&& 0xfe) != 0x0e || nSect.toNat != surf.sect.ordinal || nVal != surf.sect.addr then
            throw s!"surface symbol '{surf.shortName}' does not match section ordinal {surf.sect.ordinal} and addr {toHex surf.sect.addr.toNat}"
        pure (.yield ())) = .ok () := by
    intro len; induction len with
    | zero =>
      intro start hB
      have hGe : validatedSurfaces.toList.length ≤ start := by simp at hB ⊢; omega
      rw [List.drop_eq_nil_of_le hGe]; rfl
    | succ l ih =>
      intro start hB
      have hLt : start < validatedSurfaces.toList.length := by simp; omega
      rw [List.drop_eq_getElem_cons hLt, List.forIn_cons]
      have hGet : validatedSurfaces.toList[start]'hLt = validatedSurfaces[start]! := by
        rw [getElem!_pos validatedSurfaces start (by omega)]; rfl
      rw [hGet]
      have hV := hValSurfAt start (by omega)
      have hOrdEq := (L.hSurfVmBase start (by omega)).2
      have hOrdU8 : L.surfOrdinals[start]!.toUInt8.toNat = L.surfOrdinals[start]! :=
        u8_toNat_of_lt _ (by rw [hOrdEq]; cases prog.scratch.isSome <;> cases prog.kernel.isSome <;> simp <;> omega)
      rw [hV.1, hFindSym start (by omega), hV.2.1, hV.2.2]
      simp only [show ((0x0f : UInt8) &&& 0xfe != 0x0e) = false from rfl, hOrdU8,
        bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact ih (start + 1) (by omega)
  have hDone : forIn (m := Except String) validatedSurfaces () (fun surf _ => do
        match symMap.find? (fun (nm, _, _, _) => nm == surf.shortName) with
        | none => throw s!"surface short_name '{surf.shortName}' missing from symbol table"
        | some (_, nType, nSect, nVal) =>
          if (nType &&& 0xfe) != 0x0e || nSect.toNat != surf.sect.ordinal || nVal != surf.sect.addr then
            throw s!"surface symbol '{surf.shortName}' does not match section ordinal {surf.sect.ordinal} and addr {toHex surf.sect.addr.toNat}"
        pure (.yield ())) = .ok () := by
    rw [← Array.forIn_toList]; simpa using hSurfLoop validatedSurfaces.size 0 (by omega)
  exact except_bind_ok_intro hDone rfl)

/-- §9 relocation validation loop: succeeds and returns `prog.relocations.map (·.patchOffset)`. -/
theorem validateHwx_relocs_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (tsInfo : TaskStreamInfo)
    (hTsPay : ∀ off, (L.encText.payloadSites.map (fun (_, _, _, o) => o)).contains off = true →
      tsInfo.isPayloadSite off = true)
    (kSec : SectionInfo) (kb : ByteArray) (kAddr : UInt64) (kOrd : Nat)
    (hKern : prog.kernel = some kb) (hKAddr : L.kernVmAddr? = some kAddr) (hKOrd : L.kernOrdinal? = some kOrd)
    (hKSec : kSec.addr = kAddr ∧ kSec.size = kb.size.toUInt64 ∧ kSec.ordinal = kOrd)
    (hRelNE : (!prog.relocations.isEmpty) = true) :
    forIn (m := Except String) (List.range' 0 prog.relocations.size) (#[] : Array UInt32) (fun ri relocPatches => do
      let rOff := L.reloff + ri * 8
      let patch ← readU32LE bs rOff
      let info ← readU32LE bs (rOff + 4)
      if patch.toNat % 4 != 0 || patch.toNat + 4 > L.encText.bytes.size then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} misaligned or out of bounds"
      if relocPatches.contains patch then
        throw s!"relocation {ri}: duplicate patch offset {toHex patch.toNat}"
      if !tsInfo.isPayloadSite patch.toNat then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} does not target a register-record payload word"
      let rType := info >>> 24
      let rOrd := (info &&& 0xffffff).toNat
      if rType != 7 || rOrd != kSec.ordinal then
        throw s!"relocation {ri}: info {toHex info.toNat} does not match type=7, ordinal={kSec.ordinal}"
      let addend ← readU32LE L.encText.bytes patch.toNat
      if addend.toUInt64 >= kSec.size then
        throw s!"relocation {ri}: addend {toHex addend.toNat} >= kernel size {toHex kSec.size.toNat}"
      let _ ← addU64 kSec.addr addend.toUInt64 s!"relocation {ri} target"
      pure (.yield (relocPatches.push patch))) = .ok (prog.relocations.map (·.patchOffset)) := by
  have hRelV := L.hRelocsValid hRelNE
  rcases hRelV with ⟨kb', kAddr', hK', hKA', hRelCnt, hRelAt, hRelNodup⟩
  rw [hKern] at hK'; cases hK'
  rw [hKAddr] at hKA'; cases hKA'
  have hKSpec := L.hKernSpec
  unfold KernLayoutSpec at hKSpec
  simp only [hKern, hKAddr, hKOrd] at hKSpec
  have hKOrdLt : kOrd < 16 := by
    have hEq := hKSpec.2.2.2.2.2; rw [hEq]; cases prog.scratch.isSome <;> decide
  have hKbSzU64 : kb.size.toUInt64.toNat = kb.size :=
    u64_toNat_of_le _ (by have := hKSpec.2.1; unfold maxSegmentVmSize maxU64Nat at *; omega)
  let inv : Nat → Array UInt32 → Prop := fun k acc =>
    acc.size = k ∧ ∀ j, j < k → acc[j]! = prog.relocations[j]!.patchOffset
  obtain ⟨res, hY, hResSz, hResAt⟩ := forInRangeYields_ind
    (f := fun ri relocPatches => do
      let rOff := L.reloff + ri * 8
      let patch ← readU32LE bs rOff
      let info ← readU32LE bs (rOff + 4)
      if patch.toNat % 4 != 0 || patch.toNat + 4 > L.encText.bytes.size then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} misaligned or out of bounds"
      if relocPatches.contains patch then
        throw s!"relocation {ri}: duplicate patch offset {toHex patch.toNat}"
      if !tsInfo.isPayloadSite patch.toNat then
        throw s!"relocation {ri}: patch offset {toHex patch.toNat} does not target a register-record payload word"
      let rType := info >>> 24
      let rOrd := (info &&& 0xffffff).toNat
      if rType != 7 || rOrd != kSec.ordinal then
        throw s!"relocation {ri}: info {toHex info.toNat} does not match type=7, ordinal={kSec.ordinal}"
      let addend ← readU32LE L.encText.bytes patch.toNat
      if addend.toUInt64 >= kSec.size then
        throw s!"relocation {ri}: addend {toHex addend.toNat} >= kernel size {toHex kSec.size.toNat}"
      let _ ← addU64 kSec.addr addend.toUInt64 s!"relocation {ri} target"
      pure (.yield (relocPatches.push patch)))
    0 prog.relocations.size inv (s0 := (#[] : Array UInt32))
    ⟨rfl, fun _ h => by omega⟩ (by
      intro ri acc hri ⟨hAccSz, hAccAt⟩
      simp only [Nat.zero_add]
      have hRd := L.hPayloads.2.2.2.1 kOrd hKOrd hRelNE ri hri
      have hAt := hRelAt ri hri
      rcases hAt with ⟨hMod4, hFit, hPayC, addend, hAddRd, hAddLt, hAddSum⟩
      have hNotDup : acc.contains prog.relocations[ri]!.patchOffset = false := by
        rw [array_contains_eq_false_iff]
        intro j hj; rw [hAccAt j (by omega)]
        exact hRelNodup j ri (by omega) hri
      have hPayT : tsInfo.isPayloadSite prog.relocations[ri]!.patchOffset.toNat = true := hTsPay _ hPayC
      have hInfoDec := relocInfo_decode kOrd hKOrdLt
      have hAddU64 : addend.toUInt64.toNat = addend.toNat := UInt32.toNat_toUInt64 addend
      have hNotGe : ¬ (addend.toUInt64 ≥ kSec.size) := by
        intro hGe; have : addend.toUInt64.toNat ≥ kSec.size.toNat := hGe
        rw [hAddU64, hKSec.2.1, hKbSzU64] at this; omega
      have hAddOk := addU64_ok_of_le kSec.addr addend.toUInt64 s!"relocation {ri} target"
        (by rw [hKSec.1, hAddU64]; exact hAddSum)
      refine ⟨acc.push prog.relocations[ri]!.patchOffset, ?_, by rw [Array.size_push, hAccSz], fun j hj => ?_⟩
      · simp only [hRd.1, hRd.2,
          show (prog.relocations[ri]!.patchOffset.toNat % 4 != 0 || decide (prog.relocations[ri]!.patchOffset.toNat + 4 > L.encText.bytes.size)) = false by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega,
          hNotDup, hPayT, Bool.not_true, hInfoDec.1, hInfoDec.2, hKSec.2.2,
          bne_self_eq_false, Bool.or_self, hAddRd, hNotGe, hAddOk,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      · by_cases heq : j = ri
        · subst heq; rw [← hAccSz]; exact array_get!_push_eq acc _
        · rw [array_get!_push_lt acc _ j (by omega)]; exact hAccAt j (by omega))
  have hResEq : res = prog.relocations.map (·.patchOffset) := by
    apply Array.ext
    · rw [hResSz, Array.size_map]
    · intro i h1 h2
      have h3 := hResAt i (by omega)
      rw [getElem!_pos res i h1] at h3
      rw [h3, Array.getElem_map, getElem!_pos prog.relocations i (by omega)]
  rw [← hResEq]; exact forInRangeYields_to_forIn hY

/-- Exact `Vane.Verify.resolveBarTarget` preservation on a validated `HwxInfo` built from `HwxLayout`. -/
theorem resolveBarTarget_of_hwxLayout (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (info : HwxInfo)
    (hPd : info.programDescBytes = L.progDesc)
    (hSurfsSz : info.surfaces.size = prog.surfaces.size)
    (hSurfsAddr : ∀ i, i < prog.surfaces.size → info.surfaces[i]!.sect.addr = L.surfVmAddrs[i]!)
    (hKernAddr : ∀ kSec, info.kernelSection = some kSec → ∃ kAddr, L.kernVmAddr? = some kAddr ∧ kSec.addr = kAddr)
    (hScAddr : ∀ sSec, info.scratchSection = some sSec → ∃ scAddr, L.scratchVmAddr? = some scAddr ∧ sSec.addr = scAddr) :
    Vane.Verify.resolveBarTarget info Vane.Register.barSlotConfigZero = .ok .configZero ∧
    (∀ i, i < prog.surfaces.size →
      Vane.Verify.resolveBarTarget info (prog.barTableSlot + i.toUInt8) = .ok (.surface info.surfaces[i]!)) ∧
    (∀ kSec, info.kernelSection = some kSec →
      Vane.Verify.resolveBarTarget info (prog.barTableSlot + prog.surfaces.size.toUInt8) = .ok (.kernel kSec)) ∧
    (∀ sSec, info.scratchSection = some sSec →
      Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec)) := by
  have hBarOff : L.barTableOffset = 0x60 ∨ L.barTableOffset = 0x70 := by
    rcases L.hBarSlot with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  have hBarEq : 0x10 * (prog.barTableSlot.toNat + 1) = L.barTableOffset := by
    rcases L.hBarSlot with ⟨hs, ho⟩ | ⟨hs, ho, _⟩ <;> (rw [hs, ho]; rfl)
  obtain ⟨pdB, hPdEq, _, _, _, _, hPd40, hPdBar, _, hPd200, _, _, _, _⟩ :=
    buildProgramDescriptor_spec L.textVmAddr L.constVmAddr L.scratchVmAddr? L.surfVmAddrs L.kernVmAddr?
      L.barTableOffset (L.encText.bytes.size / 4).toUInt32 L.encText.taskCount.toUInt32
      L.encText.recordCount.toUInt32 L.workHint (prog.scratch.map (·.usable)) hBarOff
  rw [L.hProgDesc, Except.ok.injEq] at hPdEq
  subst hPdEq
  have hSurfCnt := L.hSurfCnt
  have hArrSz := L.hArrSz
  have hTextVm := L.hTextVm
  have hTextPos : 0 < L.textVmSize := by
    have h1 := alignUp_ge_local L.textFileSize pageSize
    have h2 := L.hConstPos
    omega
  -- Helper: surface addresses are strictly increasing and > pageSize + scratchVm + textVmSize
  have hSurfInc : ∀ i j, i < j → j < prog.surfaces.size → L.surfVmAddrs[i]!.toNat < L.surfVmAddrs[j]!.toNat := by
    intro i j hij hj
    have hi := (L.hSurfVmBase i (by omega)).1
    have hj' := (L.hSurfVmBase j hj).1
    have hSplit : List.range' 0 j = List.range' 0 i ++ [i] ++ List.range' (i + 1) (j - (i + 1)) := by
      have h1 := List.range'_append (s := 0) (m := i) (n := 1 + (j - (i + 1))) (step := 1)
      have h2 := List.range'_append (s := i) (m := 1) (n := j - (i + 1)) (step := 1)
      have heq : i + (1 + (j - (i + 1))) = j := by omega
      simp only [Nat.one_mul, Nat.zero_add, heq] at h1 h2
      rw [← h1, ← h2, List.append_assoc]; rfl
    have hAlPos : 0 < L.allocSizes[i]!.toNat := by
      have hNe : L.allocSizes[i]! ≠ 0 := (L.hSurfValid i (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
      by_cases h0 : L.allocSizes[i]!.toNat = 0
      · exact absurd (UInt64.toNat_inj.mp h0) hNe
      · omega
    rw [hi, hj', hSplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hSurfGtText : ∀ i, i < prog.surfaces.size → L.textVmAddr.toNat + L.textVmSize + L.kernVmSize ≤ L.surfVmAddrs[i]!.toNat := by
    intro i hi; rw [(L.hSurfVmBase i hi).1]; omega
  have hSurfFind : ∀ i, i < prog.surfaces.size →
      info.surfaces.find? (fun s => s.sect.addr == L.surfVmAddrs[i]!) = some info.surfaces[i]! := by
    intro i hi
    rw [← Array.find?_toList]
    have hAux : ∀ (len start : Nat), start + len ≤ info.surfaces.size → start ≤ i → i < start + len →
        (info.surfaces.toList.drop start).find? (fun s => s.sect.addr == L.surfVmAddrs[i]!) = some info.surfaces[i]! := by
      intro len; induction len with
      | zero => intro _ _ h1 h2; omega
      | succ l ih =>
        intro start hB h1 h2
        have hLt : start < info.surfaces.toList.length := by simp; omega
        rw [List.drop_eq_getElem_cons hLt, List.find?_cons]
        have hGet : info.surfaces.toList[start]'hLt = info.surfaces[start]! := by
          rw [getElem!_pos info.surfaces start (by omega)]; rfl
        rw [hGet, hSurfsAddr start (by omega)]
        by_cases heq : start = i
        · subst heq; simp
        · have hNe : (L.surfVmAddrs[start]! == L.surfVmAddrs[i]!) = false := by
            rw [beq_eq_false_iff_ne]; intro heq2
            have := congrArg UInt64.toNat heq2
            have := hSurfInc start i (by omega) hi; omega
          simp only [hNe]; exact ih (start + 1) (by omega) (by omega) (by omega)
    simpa using hAux info.surfaces.size 0 (by omega) (Nat.zero_le _) (by omega)
  have hSurfFindNoneOfLt : ∀ (vm : UInt64), vm.toNat < L.textVmAddr.toNat + L.textVmSize + L.kernVmSize →
      info.surfaces.find? (fun s => s.sect.addr == vm) = none := by
    intro vm hLt
    rw [← Array.find?_toList]
    have hAux : ∀ (len start : Nat), start + len = info.surfaces.size →
        (info.surfaces.toList.drop start).find? (fun s => s.sect.addr == vm) = none := by
      intro len; induction len with
      | zero =>
        intro start hB
        have hGe : info.surfaces.toList.length ≤ start := by rw [Array.length_toList]; omega
        rw [List.drop_eq_nil_of_le hGe]; rfl
      | succ l ih =>
        intro start hB
        have hLtS : start < info.surfaces.toList.length := by rw [Array.length_toList]; omega
        rw [List.drop_eq_getElem_cons hLtS, List.find?_cons]
        have hGet : info.surfaces.toList[start]'hLtS = info.surfaces[start]! := by
          rw [getElem!_pos info.surfaces start (by omega)]; rfl
        rw [hGet, hSurfsAddr start (by omega)]
        have hNe : (L.surfVmAddrs[start]! == vm) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg UInt64.toNat heq
          have := hSurfGtText start (by omega); omega
        simp only [hNe]; exact ih (start + 1) (by omega)
    simpa using hAux info.surfaces.size 0 (by omega)
  have hVmStep : ∀ (slot : UInt8) (v : UInt64), slot.toNat ≤ 63 →
      readU64LE info.programDescBytes (0x10 * (slot.toNat + 1)) = .ok v →
      ((do if slot.toNat > 63 then throw s!"BAR slot {slot} out of range 0..63"
           readU64LE info.programDescBytes (0x10 * (slot.toNat + 1))) : Except String UInt64) = .ok v := by
    intro sl v hsl hrd
    simp only [show ¬ (sl.toNat > 63) by omega, ↓reduceIte, hrd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- barSlotConfigZero = 4 → offset 0x50 → vm = 0 → .configZero
    unfold Vane.Verify.resolveBarTarget
    refine except_bind_ok_intro (hVmStep Vane.Register.barSlotConfigZero 0 (by decide) (by
      rw [hPd, show (0x10 * ((Vane.Register.barSlotConfigZero : UInt8).toNat + 1)) = 0x50 by decide]; exact hPd200)) ?_
    rfl
  · -- surface slot `prog.barTableSlot + i.toUInt8`
    intro i hi
    have hSlotNat : (prog.barTableSlot + i.toUInt8).toNat = prog.barTableSlot.toNat + i := by
      rcases L.hBarSlot with ⟨hs, _⟩ | ⟨hs, _, _⟩
      · rw [hs]; rw [UInt8.toNat_add, u8_toNat_of_lt i (by omega)]; simp [Nat.mod_eq_of_lt (show 6 + i < 256 by omega)]
      · rw [hs]; rw [UInt8.toNat_add, u8_toNat_of_lt i (by omega)]; simp [Nat.mod_eq_of_lt (show 5 + i < 256 by omega)]
    have hSlotLe : (prog.barTableSlot + i.toUInt8).toNat ≤ 63 := by
      rcases L.hBarSlot with ⟨hs, _⟩ | ⟨hs, _, _⟩ <;> (rw [hSlotNat, hs]; simp; omega)
    have hOffEq : 0x10 * ((prog.barTableSlot + i.toUInt8).toNat + 1) = L.barTableOffset + 16 * i := by
      rw [hSlotNat]; omega
    have hRd := hPdBar i (by omega)
    simp only [show i < L.surfVmAddrs.size by omega, ↓reduceIte] at hRd
    have hNe0 : (L.surfVmAddrs[i]! == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h0
      have h0N : L.surfVmAddrs[i]!.toNat = 0 := congrArg UInt64.toNat h0
      have hGt := hSurfGtText i hi
      have hT1 := hTextVm.1
      unfold pageSize at *; omega
    unfold Vane.Verify.resolveBarTarget
    refine except_bind_ok_intro (hVmStep (prog.barTableSlot + i.toUInt8) L.surfVmAddrs[i]! hSlotLe (by rw [hPd, hOffEq]; exact hRd)) ?_
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hSurfFind i hi, pure, Except.pure]
  · -- optional kernel slot `prog.barTableSlot + prog.surfaces.size.toUInt8`
    intro kSec hKSec
    obtain ⟨kAddr, hKAddr, hKAddrEq⟩ := hKernAddr kSec hKSec
    have hKSpec := L.hKernSpec
    unfold KernLayoutSpec at hKSpec
    cases hK : prog.kernel with
    | none => simp [hK, hKAddr] at hKSpec
    | some kb =>
      cases hKO : L.kernOrdinal? with
      | none => simp [hK, hKAddr, hKO] at hKSpec
      | some kOrd =>
        simp only [hK, hKAddr, hKO] at hKSpec
        have hKVmPos : 0 < L.kernVmSize := by
          have := alignUp_ge_local kb.size pageSize; have := hKSpec.1; have := hKSpec.2.2.1; omega
        have hKAddrNat : kAddr.toNat = L.textVmAddr.toNat + L.textVmSize := hKSpec.2.2.2.2.1
        have hSlotNat : (prog.barTableSlot + prog.surfaces.size.toUInt8).toNat = prog.barTableSlot.toNat + prog.surfaces.size := by
          rcases L.hBarSlot with ⟨hs, _⟩ | ⟨hs, _, _⟩
          · rw [hs, UInt8.toNat_add, u8_toNat_of_lt _ (by omega)]; simp [Nat.mod_eq_of_lt (show 6 + prog.surfaces.size < 256 by omega)]
          · rw [hs, UInt8.toNat_add, u8_toNat_of_lt _ (by omega)]; simp [Nat.mod_eq_of_lt (show 5 + prog.surfaces.size < 256 by omega)]
        have hSlotLe : (prog.barTableSlot + prog.surfaces.size.toUInt8).toNat ≤ 63 := by
          rcases L.hBarSlot with ⟨hs, _⟩ | ⟨hs, _, _⟩ <;> (rw [hSlotNat, hs]; simp; omega)
        have hOffEq : 0x10 * ((prog.barTableSlot + prog.surfaces.size.toUInt8).toNat + 1) = L.barTableOffset + 16 * prog.surfaces.size := by
          rw [hSlotNat]; omega
        have hRd := hPdBar prog.surfaces.size (by omega)
        simp only [show ¬ (prog.surfaces.size < L.surfVmAddrs.size) by omega,
          show (prog.surfaces.size == L.surfVmAddrs.size) = true by simp [hArrSz.2.2.2.1],
          hKAddr, Option.getD_some, ↓reduceIte] at hRd
        have hNe0 : (kAddr == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h0
          have h0N : kAddr.toNat = 0 := congrArg UInt64.toNat h0
          have hT1 := hTextVm.1; unfold pageSize at *; omega
        have hNoSurf := hSurfFindNoneOfLt kAddr (by omega)
        unfold Vane.Verify.resolveBarTarget
        refine except_bind_ok_intro (hVmStep (prog.barTableSlot + prog.surfaces.size.toUInt8) kAddr hSlotLe (by rw [hPd, hOffEq]; exact hRd)) ?_
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNoSurf, hKSec, hKAddrEq, beq_self_eq_true, pure, Except.pure]
  · -- optional scratch slot 3 → offset 0x40
    intro sSec hSSec
    obtain ⟨scAddr, hScA, hScEq⟩ := hScAddr sSec hSSec
    have hScSpec := L.hScratchSpec
    unfold ScratchLayoutSpec at hScSpec
    cases hS : prog.scratch with
    | none => simp [hS, hScA] at hScSpec
    | some sc =>
      cases hSV : L.scratchVmSize? with
      | none => simp [hS, hSV, hScA] at hScSpec
      | some scVm =>
        simp only [hS, hSV, hScA] at hScSpec
        have hScNat : scAddr.toNat = pageSize := hScSpec.2.2.2.2.2.2.2.2
        have hNe0 : (scAddr == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h0
          have h0N : scAddr.toNat = 0 := congrArg UInt64.toNat h0
          unfold pageSize at *; omega
        have hNoSurf := hSurfFindNoneOfLt scAddr (by have hT1 := hTextVm.1; omega)
        unfold Vane.Verify.resolveBarTarget
        refine except_bind_ok_intro (hVmStep 3 scAddr (by decide) (by
          rw [hPd, show (0x10 * ((3 : UInt8).toNat + 1)) = 0x40 from rfl, hPd40, hScA]; rfl)) ?_
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNoSurf]
        cases hKS : info.kernelSection with
        | none =>
          simp only [hSSec, hScEq, beq_self_eq_true, ↓reduceIte, pure, Except.pure]
        | some kSec =>
          obtain ⟨kAddr, hKAddr, hKEq⟩ := hKernAddr kSec hKS
          have hKSpec := L.hKernSpec
          unfold KernLayoutSpec at hKSpec
          cases hK : prog.kernel with
          | none => simp [hK, hKAddr] at hKSpec
          | some kb =>
            cases hKO : L.kernOrdinal? with
            | none => simp [hK, hKAddr, hKO] at hKSpec
            | some kOrd =>
              simp only [hK, hKAddr, hKO] at hKSpec
              have hKNe : (kSec.addr == scAddr) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                have hEqN : kSec.addr.toNat = scAddr.toNat := congrArg UInt64.toNat heq
                have hT1 := hTextVm.1
                rw [hKEq, hKSpec.2.2.2.2.1, hScNat] at hEqN; omega
              simp only [hKNe, Bool.false_eq_true, ↓reduceIte, hSSec, hScEq, beq_self_eq_true, pure, Except.pure]

/-- Generalized pairwise version of `checkRangesDisjoint_of_ordered` (allows arbitrary ordering, e.g. `fileRanges`). -/
theorem checkRangesDisjoint_of_pairwise (ranges : Array ByteRange) (kind : String)
    (minStart : Nat) (maxEnd : Option Nat)
    (hValid : ∀ i, i < ranges.size →
      ranges[i]!.size > 0 ∧ minStart ≤ ranges[i]!.start ∧
      ranges[i]!.start + ranges[i]!.size ≤ maxU64Nat + 1 ∧
      (∀ cap, maxEnd = some cap → ranges[i]!.start + ranges[i]!.size ≤ cap))
    (hPair : ∀ i j, i < j → j < ranges.size →
      ranges[i]!.start + ranges[i]!.size ≤ ranges[j]!.start ∨
      ranges[j]!.start + ranges[j]!.size ≤ ranges[i]!.start) :
    checkRangesDisjoint ranges kind minStart maxEnd = .ok () := by
  unfold checkRangesDisjoint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub, Nat.sub_zero]
  have hForList : ∀ {α : Type} (xs : List α) (f : α → Except String (ForInStep PUnit)),
      (∀ x ∈ xs, f x = .ok (.yield ())) →
      forIn (m := Except String) xs () (fun x _ => f x) = .ok () := by
    intro α xs f hf
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.forIn_cons, hf a (by simp), bind, Except.bind]
      exact ih (fun x hx => hf x (by simp [hx]))
  have hMem : ∀ r ∈ ranges.toList,
      r.size > 0 ∧ minStart ≤ r.start ∧ r.start + r.size ≤ maxU64Nat + 1 ∧
      (∀ cap, maxEnd = some cap → r.start + r.size ≤ cap) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < ranges.size := hi
    have hgi : ranges.toList[i] = ranges[i]! := by simp [getElem!_pos, hi']
    rw [hgi]; exact hValid i hi'
  rw [← Array.forIn_toList]
  rw [hForList ranges.toList _ (fun r hr => by
    have ⟨hs, hmin, hu64, hcap⟩ := hMem r hr
    simp only [show (r.size == 0) = false by simp; omega, show ¬ (r.start < minStart) by omega,
      show ¬ (r.start + r.size > maxU64Nat + 1) by omega, Bool.false_eq_true, ↓reduceIte]
    cases hme : maxEnd with
    | none => rfl
    | some cap =>
      have hle := hcap cap hme
      simp only [show ¬ (r.start + r.size > cap) by omega, ↓reduceIte, pure, Except.pure])]
  simp only [bind, Except.bind]
  rw [except_forIn_range_unit_ok 0 ranges.size _ (fun i _ hi => by
    rw [except_forIn_range_unit_ok (i + 1) (ranges.size - (i + 1)) _ (fun j hj1 hj2 => by
      have hDisj := hPair i j (by omega) (by omega)
      have hNoOv : (decide (ranges[i]!.start < ranges[j]!.start + ranges[j]!.size) &&
          decide (ranges[j]!.start < ranges[i]!.start + ranges[i]!.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases hDisj with h1 | h2
        · right; omega
        · left; omega
      simp only [hNoOv, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    rfl)]
  rfl

theorem taskLayoutsChain_recordLimit_le {bs : ByteArray} {hasTrailing : Bool}
    {pos endPos r l : Nat} {ts : List TaskLayout} {sites : List Nat}
    (hc : TaskLayoutsChain bs hasTrailing pos ts endPos r l sites) :
    l ≤ endPos - pos := by
  induction ts generalizing pos r l sites with
  | nil =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc; omega
  | cons t tl ih =>
    obtain ⟨hSt, hAt, tlRecs, tlLim, tlSites, hTl, _, hLimEq, _⟩ := hc
    obtain ⟨hEndEq, _, hNextEq, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hAt
    obtain ⟨hRecLe, _, _⟩ := recListAt_bounds_and_sorted hRecs
    obtain ⟨hTlLe, _, _⟩ := taskLayoutsChain_bounds_and_sorted hTl
    have hIH := ih hTl
    have hEndLeNext : t.endPos ≤ t.nextPos := by
      rw [hNextEq]; split
      · exact alignUp_ge_local _ _
      · exact Nat.le_refl _
    omega

/-- §4 program descriptor validation step: exact byte-for-byte match against `buildProgramDescriptor`. -/
theorem validateHwx_progDesc_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (textSec constSec : SectionInfo)
    (kernSection? scratchSection? : Option SectionInfo)
    (validatedSurfaces : Array ValidatedSurface)
    (tsInfo : TaskStreamInfo)
    (hText : textSec.addr = L.textVmAddr ∧ textSec.size = L.encText.bytes.size.toUInt64)
    (hConst : constSec.addr = L.constVmAddr)
    (hKern : kernSection?.map (·.addr) = L.kernVmAddr?)
    (hScIsSome : scratchSection?.isSome = prog.scratch.isSome)
    (hScAddr : scratchSection?.map (·.addr) = L.scratchVmAddr?)
    (hScSize : ∀ sc sSec, prog.scratch = some sc → scratchSection? = some sSec → sSec.size = sc.size)
    (hSurfAddrs : validatedSurfaces.map (·.sect.addr) = L.surfVmAddrs)
    (hSurfVmSum : validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0 = L.totalSurfVmSize)
    (hTsMeta : tsInfo.taskCount = L.encText.taskCount ∧ tsInfo.recordLimit = L.encText.recordLimit) :
    let prof := prog.target.profile
    let hasScratch := scratchSection?.isSome
    let pdOff := L.progDescOff
    let pdSize := L.progDesc.size
    (do
      if hasScratch && pdSize != progDescScratchSize then
        throw s!"scratch-backed HWX must use 0x8c0 program descriptor, got {toHex pdSize}"
      if !hasScratch && pdSize != progDescLinearSize then
        throw s!"linear HWX must use 0x8a0 program descriptor, got {toHex pdSize}"
      let pdActual ← readSlice bs pdOff pdSize
      let barTableOff ←
        if prof.allowSlot5BarTable then
          let slot5 ← readU64LE pdActual 0x60
          pure (if slot5 != 0 then 0x60 else 0x70)
        else
          pure 0x70
      let records ← readU32LE pdActual 0x860
      if records.toNat < 1 || records.toNat > tsInfo.recordLimit then
        throw s!"program descriptor records {records} out of range 1..{tsInfo.recordLimit}"
      let totalSurfVm := validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0
      let (usable?, workHint) ←
        if hasScratch then
          let u ← readU32LE pdActual 0x858
          let scSec := scratchSection?.get!
          if u == 0 || u.toUInt64 > scSec.size then
            throw s!"program descriptor scratch usable {u} out of range 1..{scSec.size}"
          let wh ← readU32LE pdActual 0x8b0
          pure (some u, wh)
        else
          let wh ← readU32LE pdActual 0x890
          pure (none, wh)
      if workHint.toNat > totalSurfVm then
        throw s!"program descriptor work_hint {workHint} exceeds sum of surface vmsizes {totalSurfVm}"
      let pdExpected ← buildProgramDescriptor
        textSec.addr constSec.addr
        (scratchSection?.map (·.addr))
        (validatedSurfaces.map (·.sect.addr))
        (kernSection?.map (·.addr))
        barTableOff
        (textSec.size / 4).toUInt32
        tsInfo.taskCount.toUInt32
        records
        workHint
        usable?
      checkBytesEqual pdActual pdExpected "program descriptor"
      pure (pdActual, barTableOff, records, usable?, workHint) :
      Except String (ByteArray × Nat × UInt32 × Option UInt32 × UInt32)) =
      .ok (L.progDesc, L.barTableOffset, L.encText.recordCount.toUInt32, prog.scratch.map (·.usable), L.workHint) := by
  have hBarOff : L.barTableOffset = 0x60 ∨ L.barTableOffset = 0x70 := by
    rcases L.hBarSlot with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨pdB, hPdEq, hPdSz, _, _, _, _, hPdBar, hPd60Zero, _, hPd858, hPd860, hPd890, hPd8b0⟩ :=
    buildProgramDescriptor_spec L.textVmAddr L.constVmAddr L.scratchVmAddr? L.surfVmAddrs L.kernVmAddr?
      L.barTableOffset (L.encText.bytes.size / 4).toUInt32 L.encText.taskCount.toUInt32
      L.encText.recordCount.toUInt32 L.workHint (prog.scratch.map (·.usable)) hBarOff
  rw [L.hProgDesc, Except.ok.injEq] at hPdEq
  subst hPdEq
  have hScSame : L.scratchVmAddr?.isSome = prog.scratch.isSome := by
    have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;> simp [h1, h2, h3] at hS ⊢
  have hPdSlice : readSlice bs L.progDescOff L.progDesc.size = .ok L.progDesc :=
    chunkAt_readSlice_full L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSzOk1 : (scratchSection?.isSome && L.progDesc.size != progDescScratchSize) = false := by
    rw [hScIsSome, hPdSz, hScSame]; cases prog.scratch.isSome <;> simp
  have hSzOk2 : (!scratchSection?.isSome && L.progDesc.size != progDescLinearSize) = false := by
    rw [hScIsSome, hPdSz, hScSame]; cases prog.scratch.isSome <;> simp
  have hEncSzMax : L.encText.bytes.size ≤ maxTextSize :=
    (encodeTaskStream_produces_chain prog.target prog.taskStream L.encText L.hEnc).2.1
  have hRecU32 : L.encText.recordCount.toUInt32.toNat = L.encText.recordCount := by
    have hR := L.hRecBounds
    have hCh := encodeTaskStream_produces_chain prog.target prog.taskStream L.encText L.hEnc
    rcases hCh.2.2.2.2.2.2.2.2.2 with ⟨ts, tasksEnd, _, hChain, hFinSz, _⟩
    have hLimLe := taskLayoutsChain_recordLimit_le hChain
    have hTasksLe : tasksEnd ≤ L.encText.bytes.size := by
      rw [hFinSz]; exact Nat.le_add_right _ _
    have hLimBound : L.encText.recordLimit ≤ maxU32Nat := by
      unfold maxTextSize maxU32Nat at *; omega
    exact u32_toNat_of_le _ (by omega)
  have hRecOk : (decide (L.encText.recordCount.toUInt32.toNat < 1) || decide (L.encText.recordCount.toUInt32.toNat > tsInfo.recordLimit)) = false := by
    rw [hRecU32, hTsMeta.2]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; have := L.hRecBounds; omega
  have hTextDiv : (textSec.size / 4).toUInt32 = (L.encText.bytes.size / 4).toUInt32 := by
    rw [hText.2]
    have hSz64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
      u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    show (L.encText.bytes.size.toUInt64 / 4).toUInt32.toNat = (L.encText.bytes.size / 4).toUInt32.toNat
    simp [UInt64.toUInt32, UInt64.toNat_div, hSz64]
  have hAfterBar : ∀ (btOff : Nat), btOff = L.barTableOffset →
      (do
        let records ← readU32LE L.progDesc 0x860
        if records.toNat < 1 || records.toNat > tsInfo.recordLimit then
          throw s!"program descriptor records {records} out of range 1..{tsInfo.recordLimit}"
        let totalSurfVm := validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0
        let (usable?, workHint) ←
          if scratchSection?.isSome then
            let u ← readU32LE L.progDesc 0x858
            let scSec := scratchSection?.get!
            if u == 0 || u.toUInt64 > scSec.size then
              throw s!"program descriptor scratch usable {u} out of range 1..{scSec.size}"
            let wh ← readU32LE L.progDesc 0x8b0
            pure (some u, wh)
          else
            let wh ← readU32LE L.progDesc 0x890
            pure (none, wh)
        if workHint.toNat > totalSurfVm then
          throw s!"program descriptor work_hint {workHint} exceeds sum of surface vmsizes {totalSurfVm}"
        let pdExpected ← buildProgramDescriptor
          textSec.addr constSec.addr
          (scratchSection?.map (·.addr))
          (validatedSurfaces.map (·.sect.addr))
          (kernSection?.map (·.addr))
          btOff
          (textSec.size / 4).toUInt32
          tsInfo.taskCount.toUInt32
          records
          workHint
          usable?
        checkBytesEqual L.progDesc pdExpected "program descriptor"
        pure (L.progDesc, btOff, records, usable?, workHint) :
        Except String (ByteArray × Nat × UInt32 × Option UInt32 × UInt32)) =
      .ok (L.progDesc, L.barTableOffset, L.encText.recordCount.toUInt32, prog.scratch.map (·.usable), L.workHint) := by
    intro btOff hBt; subst hBt
    refine except_bind_ok_intro hPd860 ?_
    simp only [hRecOk, Bool.false_eq_true, ↓reduceIte]
    have hWorkOk : ¬ (L.workHint.toNat > L.totalSurfVmSize) := by have := L.hWorkHint; omega
    have hAfterU : ∀ (u? : Option UInt32) (wh : UInt32),
        u? = prog.scratch.map (·.usable) → wh = L.workHint →
        (do
          if wh.toNat > validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0 then
            throw s!"program descriptor work_hint {wh} exceeds sum of surface vmsizes {validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0}"
          let pdExpected ← buildProgramDescriptor
            textSec.addr constSec.addr
            (scratchSection?.map (·.addr))
            (validatedSurfaces.map (·.sect.addr))
            (kernSection?.map (·.addr))
            L.barTableOffset
            (textSec.size / 4).toUInt32
            tsInfo.taskCount.toUInt32
            L.encText.recordCount.toUInt32
            wh
            u?
          checkBytesEqual L.progDesc pdExpected "program descriptor"
          pure (L.progDesc, L.barTableOffset, L.encText.recordCount.toUInt32, u?, wh) :
          Except String (ByteArray × Nat × UInt32 × Option UInt32 × UInt32)) =
        .ok (L.progDesc, L.barTableOffset, L.encText.recordCount.toUInt32, prog.scratch.map (·.usable), L.workHint) := by
      intro u? wh hu hwh; subst hu; subst hwh
      rw [hSurfVmSum]
      simp only [hWorkOk, ↓reduceIte, hText.1, hConst, hScAddr, hSurfAddrs, hKern, hTextDiv, hTsMeta.1]
      refine except_bind_ok_intro L.hProgDesc ?_
      refine except_bind_ok_intro (checkBytesEqual_self L.progDesc "program descriptor") ?_
      rfl
    cases hS : prog.scratch with
    | none =>
      have hScN : scratchSection?.isSome = false := by rw [hScIsSome, hS]; rfl
      have hVaN : L.scratchVmAddr?.isNone = true := by
        have hSp := L.hScratchSpec; unfold ScratchLayoutSpec at hSp
        cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;> simp [hS, h1, h2] at hSp ⊢
      simp only [hScN, Bool.false_eq_true, ↓reduceIte]
      refine except_bind_ok_intro (hPd890 hVaN) ?_
      simpa [hS] using hAfterU none L.workHint (by simp [hS]) rfl
    | some sc =>
      have hScT : scratchSection?.isSome = true := by rw [hScIsSome, hS]; rfl
      have hVaT : L.scratchVmAddr?.isSome = true := by rw [hScSame, hS]; rfl
      cases hSSec : scratchSection? with
      | none => simp [hSSec] at hScT
      | some sSec =>
        have hSzEq := hScSize sc sSec hS hSSec
        have hScSp := L.hScratchSpec; unfold ScratchLayoutSpec at hScSp
        cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;> simp [hS, h1, h2] at hScSp
        have hUNe0 : sc.usable ≠ 0 := hScSp.2.2.1
        have hULe : sc.usable.toUInt64 ≤ sc.size := hScSp.2.2.2.1
        have hUBad : ((sc.usable == 0) || decide (sc.usable.toUInt64 > sSec.size)) = false := by
          rw [hSzEq]; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          exact ⟨hUNe0, Nat.not_lt.mpr hULe⟩
        have h858' : readU32LE L.progDesc 0x858 = .ok sc.usable := by simpa [hVaT, hS] using hPd858
        dsimp only [Option.isSome, Option.get!]
        simp only [↓reduceIte]
        refine except_bind_ok_intro h858' ?_
        split
        · rename_i hBad
          have hT : (sc.usable == 0 || decide (sc.usable.toUInt64 > sSec.size)) = true := hBad
          rw [hUBad] at hT; cases hT
        · refine except_bind_ok_intro (hPd8b0 hVaT) ?_
          simpa [hS, hSSec] using hAfterU (some sc.usable) L.workHint (by simp [hS]) rfl
  dsimp only
  simp only [hSzOk1, hSzOk2, Bool.false_eq_true, ↓reduceIte]
  refine except_bind_ok_intro hPdSlice ?_
  rcases L.hBarSlot with ⟨_, h70⟩ | ⟨_, h60, hAllow5⟩
  · cases hA : prog.target.profile.allowSlot5BarTable with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hAfterBar 0x70 h70.symm
    | true =>
      simp only [↓reduceIte]
      refine except_bind_ok_intro (hPd60Zero h70) ?_
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hAfterBar 0x70 h70.symm
  · simp only [hAllow5, ↓reduceIte]
    have hSurf0 := hPdBar 0 (by omega)
    have h0Lt : 0 < L.surfVmAddrs.size := by have := L.hArrSz; have := L.hSurfCnt; omega
    simp only [h60, Nat.mul_zero, Nat.add_zero, h0Lt, ↓reduceIte] at hSurf0
    have hNe0 : (L.surfVmAddrs[0]! != 0) = true := by
      rw [bne_iff_ne]; intro h0
      have h1 : L.surfVmAddrs[0]!.toNat = 0 := congrArg UInt64.toNat h0
      have h2 := (L.hSurfVmBase 0 (by have := L.hSurfCnt; omega)).1
      have h3 := L.hTextVm.1
      have hSum0 : ((List.range' 0 0).map (fun j => L.allocSizes[j]!.toNat)).sum = 0 := rfl
      rw [hSum0, h3] at h2; unfold pageSize at h2; omega
    refine except_bind_ok_intro hSurf0 ?_
    simp only [hNe0, ↓reduceIte]
    exact hAfterBar 0x60 h60.symm

/-- One iteration of `validateHwx`'s inner `for si in [:nsects.toNat]` section parser. -/
theorem validateHwx_sectionStep_ok
    (bs cSeg cSec : ByteArray) (cursor si : Nat)
    (segName sectName : String) (vmaddr vmsize addr size : UInt64)
    (offset align reloff nreloc sFlags : UInt32)
    (allSections : Array SectionInfo) (sectVmRanges : Array ByteRange) (segSects : Array SectionInfo)
    (hCSeg : ChunkAt bs cursor cSeg) (hCSec : ChunkAt bs (cursor + 72 + si * 80) cSec)
    (hSegSpec : ∃ fo fs pr ns fl, segHeaderSpec segName vmaddr vmsize fo fs pr ns fl = .ok cSeg)
    (hSecSpec : sectHeaderSpec sectName segName addr size offset align reloff nreloc sFlags = .ok cSec)
    (hAlignLe : align ≤ 31)
    (hAddrAl : addr.toNat % (1 <<< align.toNat) = 0)
    (hSizeNe : size ≠ 0)
    (hSegSum : vmaddr.toNat + vmsize.toNat ≤ maxU64Nat)
    (hInSeg : vmaddr.toNat ≤ addr.toNat ∧ addr.toNat + size.toNat ≤ vmaddr.toNat + vmsize.toNat)
    (hOrdLe : allSections.size + 1 ≤ 8) :
    let sOff := cursor + 72 + si * 80
    let sInfo : SectionInfo := {
      ordinal := allSections.size + 1
      sectName := sectName
      segName := segName
      addr := addr
      size := size
      offset := offset
      align := align
      reloff := reloff
      nreloc := nreloc
      flags := sFlags
    }
    (do
      let sectName' ← readFixedAscii bs sOff 16 s!"section name in '{segName}'"
      let parentSegRaw ← readSlice bs (cursor + 8) 16
      let sectSegRaw ← readSlice bs (sOff + 16) 16
      checkBytesEqual sectSegRaw parentSegRaw s!"section '{sectName'}' segname vs parent '{segName}'"
      let addr' ← readU64LE bs (sOff + 0x20)
      let size' ← readU64LE bs (sOff + 0x28)
      let offset' ← readU32LE bs (sOff + 0x30)
      let align' ← readU32LE bs (sOff + 0x34)
      let reloff' ← readU32LE bs (sOff + 0x38)
      let nreloc' ← readU32LE bs (sOff + 0x3c)
      let sFlags' ← readU32LE bs (sOff + 0x40)
      checkAllZero bs (sOff + 0x44) 12 s!"section '{segName},{sectName'}' reserved bytes"
      if align' > 31 then
        throw s!"section '{segName},{sectName'}': align {align'} > 31"
      let alignBytes := 1 <<< align'.toNat
      if addr'.toNat % alignBytes != 0 then
        throw s!"section '{segName},{sectName'}': addr {toHex addr'.toNat} not aligned to 2^{align'}"
      if size' == 0 then
        throw s!"section '{segName},{sectName'}': size must be > 0"
      let sectEnd ← addU64 addr' size' s!"section '{segName},{sectName'}' end"
      let segEnd ← addU64 vmaddr vmsize s!"segment '{segName}' end"
      if addr' < vmaddr || sectEnd > segEnd then
        throw s!"section '{segName},{sectName'}' [{toHex addr'.toNat}, {toHex sectEnd.toNat}) outside parent segment"
      let ord := allSections.size + 1
      if ord > 8 then
        throw "total section count exceeds maximum 8"
      let sI : SectionInfo := {
        ordinal := ord, sectName := sectName', segName := segName, addr := addr', size := size',
        offset := offset', align := align', reloff := reloff', nreloc := nreloc', flags := sFlags'
      }
      pure (.yield (allSections.push sI,
        sectVmRanges.push { label := s!"sect:{segName},{sectName'}#{ord}", start := addr'.toNat, size := size'.toNat },
        segSects.push sI)) :
      Except String (ForInStep (Array SectionInfo × Array ByteRange × Array SectionInfo))) =
      .ok (.yield (allSections.push sInfo,
        sectVmRanges.push { label := s!"sect:{segName},{sectName}#{allSections.size + 1}", start := addr.toNat, size := size.toNat },
        segSects.push sInfo)) := by
  rcases hSegSpec with ⟨fo, fs, pr, ns, fl, hSeg⟩
  obtain ⟨hSegSz, _, _, _, ⟨nb1, hNb1Enc, hNb1Rd⟩, _, _, _, _, _, _, _, _⟩ := segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hSeg
  obtain ⟨hSecSz, hSecNm, ⟨nb2, hNb2Enc, hNb2Rd⟩, hRdAddr, hRdSz, hRdOff, hRdAl, hRdRel, hRdNrel, hRdFl, hZero⟩ :=
    sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hSecSpec
  rw [hNb1Enc, Except.ok.injEq] at hNb2Enc; subst hNb2Enc
  have hNmBs : readFixedAscii bs (cursor + 72 + si * 80) 16 s!"section name in '{segName}'" = .ok sectName := by
    have h1 := chunkAt_readFixedAscii hCSec (p := 0) (width := 16) (lbl := s!"section name in '{segName}'") (by omega) (hSecNm _)
    simpa using h1
  have hParBs : readSlice bs (cursor + 8) 16 = .ok nb1 := by
    rw [chunkAt_readSlice hCSeg (p := 8) (len := 16) (by omega)]; exact hNb1Rd
  have hSecSegBs : readSlice bs (cursor + 72 + si * 80 + 16) 16 = .ok nb1 := by
    rw [chunkAt_readSlice hCSec (p := 16) (len := 16) (by omega)]; exact hNb2Rd
  have hAddrBs : readU64LE bs (cursor + 72 + si * 80 + 0x20) = .ok addr := by
    rw [chunkAt_readU64LE hCSec (by omega)]; exact hRdAddr
  have hSzBs : readU64LE bs (cursor + 72 + si * 80 + 0x28) = .ok size := by
    rw [chunkAt_readU64LE hCSec (by omega)]; exact hRdSz
  have hOffBs : readU32LE bs (cursor + 72 + si * 80 + 0x30) = .ok offset := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdOff
  have hAlBs : readU32LE bs (cursor + 72 + si * 80 + 0x34) = .ok align := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdAl
  have hRelBs : readU32LE bs (cursor + 72 + si * 80 + 0x38) = .ok reloff := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdRel
  have hNrelBs : readU32LE bs (cursor + 72 + si * 80 + 0x3c) = .ok nreloc := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdNrel
  have hFlBs : readU32LE bs (cursor + 72 + si * 80 + 0x40) = .ok sFlags := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdFl
  have hZeroBs : checkAllZero bs (cursor + 72 + si * 80 + 0x44) 12 s!"section '{segName},{sectName}' reserved bytes" = .ok () :=
    chunkAt_checkAllZero hCSec (by omega) (hZero _)
  have hAddSect := addU64_ok_of_le addr size s!"section '{segName},{sectName}' end" (by omega)
  have hSectEndNat : (addr + size).toNat = addr.toNat + size.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold maxU64Nat at *; omega
  have hAddSeg := addU64_ok_of_le vmaddr vmsize s!"segment '{segName}' end" hSegSum
  have hSegEndNat : (vmaddr + vmsize).toNat = vmaddr.toNat + vmsize.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold maxU64Nat at *; omega
  have hInSegF : (decide (addr < vmaddr) || decide (addr + size > vmaddr + vmsize)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro hLt; exact absurd hLt (Nat.not_lt.mpr hInSeg.1)
    · intro hGt; have : (addr + size).toNat > (vmaddr + vmsize).toNat := hGt; omega
  have hSz0F : (size == 0) = false := by rw [beq_eq_false_iff_ne]; exact hSizeNe
  have hAlGtF : ¬ (align > 31) := Nat.not_lt.mpr hAlignLe
  have hModF : (addr.toNat % (1 <<< align.toNat) != 0) = false := by rw [bne_eq_false_iff_eq]; exact hAddrAl
  have hOrdGtF : ¬ (allSections.size + 1 > 8) := by omega
  dsimp only
  simp only [hNmBs, hParBs, hSecSegBs, checkBytesEqual_self, hAddrBs, hSzBs, hOffBs, hAlBs,
    hRelBs, hNrelBs, hFlBs, hZeroBs, hAlGtF, hModF, hSz0F, hAddSect, hAddSeg, hInSegF, hOrdGtF,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

end Vane.Proofs.C5HwxRoundTrip



