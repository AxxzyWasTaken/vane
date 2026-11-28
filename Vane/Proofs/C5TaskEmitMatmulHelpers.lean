import Vane.Proofs.C5TaskEmitDefs

/-!
# Sub-Milestone C5b — Section 3.5 Helpers: `emitNeMatmulTask` Chunk & Membership Lemmas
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
-- 3.5 Task-Level Emitter 5: `emitNeMatmulTask` → `Vane.Verify.verifyNeMatmulTaskMulti`
-- ----------------------------------------------------------------------------

theorem c5_forIn_except_unit_of_false {α : Type} (xs : Array α) (p : α → Bool) (err : α → String)
    (h : ∀ x ∈ xs.toList, p x = false) :
    forIn (m := Except String) xs () (fun x _ => if p x then throw (err x) else pure (.yield ())) = .ok () := by
  rw [← Array.forIn_toList]
  have hL : ∀ (ls : List α), (∀ x ∈ ls, p x = false) →
      forIn (m := Except String) ls () (fun x _ => if p x then throw (err x) else pure (.yield ())) = .ok () := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hl
      have ha : p a = false := hl a (by simp)
      simp only [List.forIn_cons, ha, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      exact ih (fun x hx => hl x (by simp [hx]))
  exact hL xs.toList h

theorem c5_forIn_noDup_ok (ws : Array DecodedWrite) (err : DecodedWrite → String)
    (hNodup : (ws.toList.map (·.byteAddr)).Nodup) :
    (do
      let mut seen : Array Nat := #[]
      for w in ws do
        if seen.contains w.byteAddr then
          throw (err w)
        seen := seen.push w.byteAddr
      pure () : Except String Unit) = Except.ok () := by
  have hAux : ∀ (ls : List DecodedWrite) (s : Array Nat),
      (∀ w ∈ ls, w.byteAddr ∉ s.toList) → (ls.map (·.byteAddr)).Nodup →
      forIn (m := Except String) ls s
        (fun w s => if s.contains w.byteAddr then throw (err w) else pure (.yield (s.push w.byteAddr))) =
        Except.ok (s ++ (ls.map (·.byteAddr)).toArray) := by
    intro ls
    induction ls with
    | nil => intro s _ _; simp [pure, Except.pure]
    | cons a tl ih =>
      intro s hD hN
      have haNot : s.contains a.byteAddr = false := by
        cases h : s.contains a.byteAddr
        · rfl
        · exfalso
          exact hD a (by simp) (Array.mem_def.mp (Array.contains_iff_mem.mp h))
      simp only [List.map_cons, List.nodup_cons] at hN
      simp only [List.forIn_cons, haNot, Bool.false_eq_true, ↓reduceIte]
      change forIn (m := Except String) tl (s.push a.byteAddr)
        (fun w s => if s.contains w.byteAddr then throw (err w) else pure (.yield (s.push w.byteAddr))) =
        Except.ok (s ++ (a.byteAddr :: tl.map (·.byteAddr)).toArray)
      rw [ih (s.push a.byteAddr) (fun w hw hmem => by
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hs | heq
        · exact hD w (by simp [hw]) hs
        · exact hN.1 (heq ▸ List.mem_map_of_mem hw)) hN.2]
      congr 1
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
  show (do
      let _ ← forIn (m := Except String) ws #[]
        (fun (w : DecodedWrite) s => if s.contains w.byteAddr then throw (err w) else pure (.yield (s.push w.byteAddr)))
      pure () : Except String Unit) = Except.ok ()
  rw [← Array.forIn_toList, hAux ws.toList #[] (fun _ _ h => by simp at h) hNodup]
  rfl

theorem c5_nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a tl ih =>
    simp only [List.nodup_cons] at hx
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨hx.1, hd a (by simp)⟩, ih hx.2 (fun b hb => hd b (by simp [hb]))⟩

theorem c5_matmul_chunkPlain_props (m chunkSize : Nat) (payloadOff : Nat → Nat)
    (hM : m ≤ 16) :
    let chunkPlain : Array RegWrite :=
      (List.range' 0 16).foldl (fun acc s =>
        if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                               { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
        else acc) #[]
    let dPlain : Array DecodedWrite := chunkPlain.map (fun w => {
      byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
    })
    (∀ w ∈ dPlain.toList, 0x5560 ≤ w.byteAddr ∧ w.byteAddr < 0x55e0) ∧
    (dPlain.toList.map (·.byteAddr)).Nodup ∧
    (∀ addr, (addr < 0x5560 ∨ 0x55e0 ≤ addr) → dPlain.find? (fun w => w.byteAddr == addr) = none) ∧
    (∀ s, s < 16 → dPlain.find? (fun w => w.byteAddr == regChunkOffset s) =
      if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) }
      else none) ∧
    (∀ s, s < 16 → dPlain.find? (fun w => w.byteAddr == regChunkSize s) =
      if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32,
                           barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }
      else none) := by
  intro chunkPlain dPlain
  have hMapFold : ∀ (xs : List Nat) (acc : Array RegWrite),
      ((xs.foldl (fun a s =>
        if s < m then a ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                             { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
        else a) acc).map (fun w => ({
          byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
        } : DecodedWrite))) =
      xs.foldl (fun (a : Array DecodedWrite) s =>
        if s < m then a ++ #[
          { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) },
          { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }]
        else a) (acc.map (fun w => {
          byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
        })) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x tl ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : x < m
      · simp only [hx, ↓reduceIte, ih, Array.map_append]
        have hM2 : Array.map (fun (w : RegWrite) => ({
            byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
          } : DecodedWrite)) #[{ byteAddr := regChunkOffset x, value := (x * chunkSize).toUInt32 },
                               { byteAddr := regChunkSize x, value := chunkSize.toUInt32 }] =
          #[{ byteAddr := regChunkOffset x, value := (x * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset x) },
            { byteAddr := regChunkSize x, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize x) }] := by
          simp
        rw [hM2]
      · simp only [hx, ↓reduceIte, ih]
  let stepD : Array DecodedWrite → Nat → Array DecodedWrite := fun a s =>
    if s < m then a ++ #[
      { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) },
      { byteAddr := regChunkSize s, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }]
    else a
  have hStepAppend : ∀ (xs : List Nat) (a b : Array DecodedWrite),
      xs.foldl stepD (a ++ b) = a ++ xs.foldl stepD b := by
    intro xs
    induction xs with
    | nil => intro a b; rfl
    | cons x tl ih =>
      intro a b
      simp only [List.foldl_cons, stepD]
      by_cases hx : x < m
      · simp only [hx, ↓reduceIte, Array.append_assoc]; exact ih a _
      · simp only [hx, ↓reduceIte]; exact ih a b
  have hMain : ∀ (len start : Nat), start + len ≤ 16 →
      let arr := (List.range' start len).foldl stepD #[]
      (∀ w ∈ arr.toList, 0x5560 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x55e0 ∧
        (w.byteAddr < 0x5560 + 4 * (start + len) ∨ (0x55a0 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x55a0 + 4 * (start + len)))) ∧
      (arr.toList.map (·.byteAddr)).Nodup ∧
      (∀ addr, (addr < 0x5560 + 4 * start ∨ (0x5560 + 4 * (start + len) ≤ addr ∧ addr < 0x55a0 + 4 * start) ∨ 0x55a0 + 4 * (start + len) ≤ addr) →
        arr.find? (fun w => w.byteAddr == addr) = none) ∧
      (∀ s, start ≤ s → s < start + len → arr.find? (fun w => w.byteAddr == regChunkOffset s) =
        if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32,
                             barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) }
        else none) ∧
      (∀ s, start ≤ s → s < start + len → arr.find? (fun w => w.byteAddr == regChunkSize s) =
        if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32,
                             barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }
        else none) := by
    intro len
    induction len with
    | zero =>
      intro start _
      refine ⟨fun _ h => by simp at h, by simp, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB
      have hRec := ih (start + 1) (by omega)
      let tail := (List.range' (start + 1) l).foldl stepD #[]
      let cur : Array DecodedWrite := #[
        { byteAddr := regChunkOffset start, value := (start * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset start) },
        { byteAddr := regChunkSize start, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize start) }]
      have hUnf : (List.range' start (l + 1)).foldl stepD #[] =
          if start < m then cur ++ tail else tail := by
        simp only [List.range', List.foldl_cons]
        by_cases hsm : start < m
        · simp only [hsm, ↓reduceIte]
          have h1 : stepD #[] start = cur := by simp [stepD, cur, hsm]
          rw [h1]
          have h2 := hStepAppend (List.range' (start + 1) l) cur #[]
          rw [Array.append_empty] at h2
          exact h2
        · simp only [hsm, ↓reduceIte]
          have h1 : stepD #[] start = #[] := by simp [stepD, hsm]
          rw [h1]
      dsimp only
      rw [hUnf]
      by_cases hsm : start < m
      · simp only [hsm, ↓reduceIte]
        have hCurToList : cur.toList = [
            { byteAddr := regChunkOffset start, value := (start * chunkSize).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset start) },
            { byteAddr := regChunkSize start, value := chunkSize.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize start) }] := rfl
        have hRange : ∀ w ∈ (cur ++ tail).toList, 0x5560 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x55e0 ∧
            (w.byteAddr < 0x5560 + 4 * (start + (l + 1)) ∨ (0x55a0 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x55a0 + 4 * (start + (l + 1)))) := by
          intro w hw
          simp only [Array.toList_append, List.mem_append] at hw
          rcases hw with hc | ht
          · rw [hCurToList] at hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · dsimp only; unfold regChunkOffset; omega
            · dsimp only; unfold regChunkSize; omega
          · have h1 := hRec.1 w ht; omega
        have hNd : ((cur ++ tail).toList.map (·.byteAddr)).Nodup := by
          rw [Array.toList_append, List.map_append]
          apply c5_nodup_append_of_disj _ hRec.2.1
          · intro a ha ht
            rw [hCurToList] at ha
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases List.mem_map.mp ht with ⟨w, hw, hwa⟩
            have h1 := hRec.1 w hw
            rcases ha with rfl | rfl
            · unfold regChunkOffset at hwa; omega
            · unfold regChunkSize at hwa; omega
          · rw [hCurToList]
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
            exact ⟨by unfold regChunkOffset regChunkSize; omega, by simp⟩
        have hOut : ∀ addr, (addr < 0x5560 + 4 * start ∨ (0x5560 + 4 * (start + (l + 1)) ≤ addr ∧ addr < 0x55a0 + 4 * start) ∨ 0x55a0 + 4 * (start + (l + 1)) ≤ addr) →
            (cur ++ tail).find? (fun w => w.byteAddr == addr) = none := by
          intro addr ha
          rw [Array.find?_append, hRec.2.2.1 addr (by omega)]
          have h1 : (regChunkOffset start == addr) = false := by unfold regChunkOffset; simp; omega
          have h2 : (regChunkSize start == addr) = false := by unfold regChunkSize; simp; omega
          rw [← Array.find?_toList, hCurToList]; simp [h1, h2]
        have hOff : ∀ s, start ≤ s → s < start + (l + 1) →
            (cur ++ tail).find? (fun w => w.byteAddr == regChunkOffset s) =
            if s < m then some { byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32,
                                 barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkOffset s) }
            else none := by
          intro s h1 h2
          rw [Array.find?_append]
          by_cases hEq : s = start
          · subst s
            rw [← Array.find?_toList, hCurToList]; simp [hsm]
          · have hne1 : (regChunkOffset start == regChunkOffset s) = false := by unfold regChunkOffset; simp; omega
            have hne2 : (regChunkSize start == regChunkOffset s) = false := by unfold regChunkSize regChunkOffset; simp; omega
            have hcNone : cur.find? (fun w => w.byteAddr == regChunkOffset s) = none := by
              rw [← Array.find?_toList, hCurToList]; simp [hne1, hne2]
            rw [hcNone, Option.none_or]
            exact hRec.2.2.2.1 s (by omega) (by omega)
        have hSz : ∀ s, start ≤ s → s < start + (l + 1) →
            (cur ++ tail).find? (fun w => w.byteAddr == regChunkSize s) =
            if s < m then some { byteAddr := regChunkSize s, value := chunkSize.toUInt32,
                                 barSlot := none, recordLen := 1, payloadOffset := payloadOff (regChunkSize s) }
            else none := by
          intro s h1 h2
          rw [Array.find?_append]
          by_cases hEq : s = start
          · subst s
            have hne1 : (regChunkOffset start == regChunkSize start) = false := by unfold regChunkOffset regChunkSize; simp
            rw [← Array.find?_toList, hCurToList]; simp [hne1, hsm]
          · have hne1 : (regChunkOffset start == regChunkSize s) = false := by unfold regChunkOffset regChunkSize; simp; omega
            have hne2 : (regChunkSize start == regChunkSize s) = false := by unfold regChunkSize; simp; omega
            have hcNone : cur.find? (fun w => w.byteAddr == regChunkSize s) = none := by
              rw [← Array.find?_toList, hCurToList]; simp [hne1, hne2]
            rw [hcNone, Option.none_or]
            exact hRec.2.2.2.2 s (by omega) (by omega)
        exact ⟨hRange, hNd, hOut, hOff, hSz⟩
      · simp only [hsm, ↓reduceIte]
        refine ⟨fun w hw => by have := hRec.1 w hw; omega, hRec.2.1,
          fun addr ha => hRec.2.2.1 addr (by omega),
          fun s h1 h2 => by
            by_cases hEq : s = start
            · subst s; simp only [hsm, ↓reduceIte]; exact hRec.2.2.1 (regChunkOffset start) (by unfold regChunkOffset; omega)
            · exact hRec.2.2.2.1 s (by omega) (by omega),
          fun s h1 h2 => by
            by_cases hEq : s = start
            · subst s; simp only [hsm, ↓reduceIte]; exact hRec.2.2.1 (regChunkSize start) (by unfold regChunkSize; omega)
            · exact hRec.2.2.2.2 s (by omega) (by omega)⟩
  have hRes := hMain 16 0 (by omega)
  have hEqD : dPlain = (List.range' 0 16).foldl stepD #[] := by
    simpa [dPlain, chunkPlain, stepD] using hMapFold (List.range' 0 16) #[]
  rw [hEqD]
  exact ⟨fun w hw => by have := hRes.1 w hw; omega, hRes.2.1,
    fun addr ha => hRes.2.2.1 addr (by omega),
    fun s hs => hRes.2.2.2.1 s (by omega) (by omega),
    fun s hs => hRes.2.2.2.2 s (by omega) (by omega)⟩

theorem c5_matmul_chunkBars_props (m : Nat) (wSlotExt : UInt32) (payloadOff : Nat → Nat)
    (_hM : m ≤ 16) :
    let chunkBars : Array BarRegWrite :=
      (List.range' 0 16).foldl (fun acc s =>
        if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        else acc) #[]
    let dBars : Array DecodedWrite := chunkBars.flatMap (fun b =>
      (Array.range b.values.size).map (fun i => {
        byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
        recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i)
      }))
    (∀ w ∈ dBars.toList, 0x5520 ≤ w.byteAddr ∧ w.byteAddr < 0x5560) ∧
    (dBars.toList.map (·.byteAddr)).Nodup ∧
    (∀ addr, (addr < 0x5520 ∨ 0x5560 ≤ addr) → dBars.find? (fun w => w.byteAddr == addr) = none) ∧
    (∀ s, s < 16 → dBars.find? (fun w => w.byteAddr == regChunkSlot s) =
      if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt,
                           barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }
      else none) := by
  intro chunkBars dBars
  let fm : BarRegWrite → Array DecodedWrite := fun b =>
    (Array.range b.values.size).map (fun i => {
      byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
      recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i)
    })
  have hFmSingle : ∀ s, fm { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] } =
      #[{ byteAddr := regChunkSlot s, value := wSlotExt, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }] := by
    intro s
    have hR1 : Array.range 1 = #[0] := rfl
    simp [fm, hR1]
  let stepB : Array DecodedWrite → Nat → Array DecodedWrite := fun a s =>
    if s < m then a ++ #[{ byteAddr := regChunkSlot s, value := wSlotExt,
                           barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }]
    else a
  have hMapFold : ∀ (xs : List Nat) (acc : Array BarRegWrite),
      (xs.foldl (fun a s =>
        if s < m then a.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        else a) acc).flatMap fm = xs.foldl stepB (acc.flatMap fm) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x tl ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : x < m
      · simp only [hx, ↓reduceIte]
        rw [ih]
        have hSt : stepB (acc.flatMap fm) x = (acc.push { baseByteAddr := regChunkSlot x, barSlot := barSlotConfigZero, values := #[wSlotExt] }).flatMap fm := by
          rw [Array.push_eq_append, Array.flatMap_append]
          have hFm1 : (#[{ baseByteAddr := regChunkSlot x, barSlot := barSlotConfigZero, values := #[wSlotExt] }]).flatMap fm =
              fm { baseByteAddr := regChunkSlot x, barSlot := barSlotConfigZero, values := #[wSlotExt] } := by
            apply Array.toList_inj.mp; simp
          rw [hFm1, hFmSingle]; simp [stepB, hx]
        rw [← hSt]
      · simp only [hx, ↓reduceIte]
        rw [ih]
        have hSt : stepB (acc.flatMap fm) x = acc.flatMap fm := by simp [stepB, hx]
        rw [hSt]
  have hStepAppend : ∀ (xs : List Nat) (a b : Array DecodedWrite),
      xs.foldl stepB (a ++ b) = a ++ xs.foldl stepB b := by
    intro xs
    induction xs with
    | nil => intro a b; rfl
    | cons x tl ih =>
      intro a b
      simp only [List.foldl_cons, stepB]
      by_cases hx : x < m
      · simp only [hx, ↓reduceIte, Array.append_assoc]; exact ih a _
      · simp only [hx, ↓reduceIte]; exact ih a b
  have hMain : ∀ (len start : Nat), start + len ≤ 16 →
      let arr := (List.range' start len).foldl stepB #[]
      (∀ w ∈ arr.toList, 0x5520 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x5520 + 4 * (start + len)) ∧
      (arr.toList.map (·.byteAddr)).Nodup ∧
      (∀ addr, (addr < 0x5520 + 4 * start ∨ 0x5520 + 4 * (start + len) ≤ addr) →
        arr.find? (fun w => w.byteAddr == addr) = none) ∧
      (∀ s, start ≤ s → s < start + len → arr.find? (fun w => w.byteAddr == regChunkSlot s) =
        if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt,
                             barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }
        else none) := by
    intro len
    induction len with
    | zero =>
      intro start _
      refine ⟨fun _ h => by simp at h, by simp, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB
      have hRec := ih (start + 1) (by omega)
      let tail := (List.range' (start + 1) l).foldl stepB #[]
      let cur : Array DecodedWrite :=
        #[{ byteAddr := regChunkSlot start, value := wSlotExt,
            barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot start) }]
      have hUnf : (List.range' start (l + 1)).foldl stepB #[] =
          if start < m then cur ++ tail else tail := by
        simp only [List.range', List.foldl_cons]
        by_cases hsm : start < m
        · simp only [hsm, ↓reduceIte]
          have h1 : stepB #[] start = cur := by simp [stepB, cur, hsm]
          rw [h1]
          have h2 := hStepAppend (List.range' (start + 1) l) cur #[]
          rw [Array.append_empty] at h2
          exact h2
        · simp only [hsm, ↓reduceIte]
          have h1 : stepB #[] start = #[] := by simp [stepB, hsm]
          rw [h1]
      dsimp only
      rw [hUnf]
      by_cases hsm : start < m
      · simp only [hsm, ↓reduceIte]
        have hCurToList : cur.toList = [
            { byteAddr := regChunkSlot start, value := wSlotExt,
              barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot start) }] := rfl
        have hRange : ∀ w ∈ (cur ++ tail).toList, 0x5520 + 4 * start ≤ w.byteAddr ∧ w.byteAddr < 0x5520 + 4 * (start + (l + 1)) := by
          intro w hw
          simp only [Array.toList_append, List.mem_append] at hw
          rcases hw with hc | ht
          · rw [hCurToList] at hc
            simp only [List.mem_singleton] at hc
            subst hc; dsimp only; unfold regChunkSlot; omega
          · have h1 := hRec.1 w ht; omega
        have hNd : ((cur ++ tail).toList.map (·.byteAddr)).Nodup := by
          rw [Array.toList_append, List.map_append]
          apply c5_nodup_append_of_disj (by rw [hCurToList]; simp) hRec.2.1
          intro a ha ht
          rw [hCurToList] at ha
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          rcases List.mem_map.mp ht with ⟨w, hw, hwa⟩
          have h1 := hRec.1 w hw; subst ha; unfold regChunkSlot at hwa; omega
        have hOut : ∀ addr, (addr < 0x5520 + 4 * start ∨ 0x5520 + 4 * (start + (l + 1)) ≤ addr) →
            (cur ++ tail).find? (fun w => w.byteAddr == addr) = none := by
          intro addr ha
          rw [Array.find?_append, hRec.2.2.1 addr (by omega)]
          have h1 : (regChunkSlot start == addr) = false := by unfold regChunkSlot; simp; omega
          rw [← Array.find?_toList, hCurToList]; simp [h1]
        have hSl : ∀ s, start ≤ s → s < start + (l + 1) →
            (cur ++ tail).find? (fun w => w.byteAddr == regChunkSlot s) =
            if s < m then some { byteAddr := regChunkSlot s, value := wSlotExt,
                                 barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff (regChunkSlot s) }
            else none := by
          intro s h1 h2
          rw [Array.find?_append]
          by_cases hEq : s = start
          · subst s; rw [← Array.find?_toList, hCurToList]; simp [hsm]
          · have hne : (regChunkSlot start == regChunkSlot s) = false := by unfold regChunkSlot; simp; omega
            have hcNone : cur.find? (fun w => w.byteAddr == regChunkSlot s) = none := by
              rw [← Array.find?_toList, hCurToList]; simp [hne]
            rw [hcNone, Option.none_or]
            exact hRec.2.2.2 s (by omega) (by omega)
        exact ⟨hRange, hNd, hOut, hSl⟩
      · simp only [hsm, ↓reduceIte]
        refine ⟨fun w hw => by have := hRec.1 w hw; omega, hRec.2.1,
          fun addr ha => hRec.2.2.1 addr (by omega),
          fun s h1 h2 => by
            by_cases hEq : s = start
            · subst s; simp only [hsm, ↓reduceIte]; exact hRec.2.2.1 (regChunkSlot start) (by unfold regChunkSlot; omega)
            · exact hRec.2.2.2 s (by omega) (by omega)⟩
  have hRes := hMain 16 0 (by omega)
  have hEqB : dBars = (List.range' 0 16).foldl stepB #[] := by
    have hEmpty : (#[] : Array BarRegWrite).flatMap fm = #[] := rfl
    simpa [dBars, chunkBars, fm, stepB, hEmpty] using hMapFold (List.range' 0 16) #[]
  rw [hEqB]
  exact ⟨fun w hw => by have := hRes.1 w hw; omega, hRes.2.1,
    fun addr ha => hRes.2.2.1 addr (by omega),
    fun s hs => hRes.2.2.2 s (by omega) (by omega)⟩

/-- Exact membership characterization of Matmul's chunk-plain writes (`regChunkOffset/Size s`, `s < m`)
    and their `barSlot = none` property. -/
theorem c5_matmul_chunkPlain_mem (m chunkSize : Nat) (payloadOff : Nat → Nat) :
    let chunkPlain := (List.range' 0 16).foldl (fun (acc : Array RegWrite) s =>
      if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                             { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
      else acc) #[]
    let dPlain := chunkPlain.map (fun w => ({
      byteAddr := w.byteAddr, value := w.value, barSlot := none, recordLen := 1, payloadOffset := payloadOff w.byteAddr
    } : DecodedWrite))
    ∀ w ∈ dPlain.toList, w.barSlot = none ∧ ∃ s, s < m ∧ (w.byteAddr = regChunkOffset s ∨ w.byteAddr = regChunkSize s) := by
  intro chunkPlain dPlain w hw
  rw [Array.toList_map, List.mem_map] at hw
  rcases hw with ⟨r, hr, rfl⟩
  refine ⟨rfl, ?_⟩
  have hGen : ∀ (ls : List Nat) (acc : Array RegWrite),
      (∀ x ∈ acc.toList, ∃ s, s < m ∧ (x.byteAddr = regChunkOffset s ∨ x.byteAddr = regChunkSize s)) →
      ∀ x ∈ (ls.foldl (fun (a : Array RegWrite) s =>
        if s < m then a ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                             { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
        else a) acc).toList,
      ∃ s, s < m ∧ (x.byteAddr = regChunkOffset s ∨ x.byteAddr = regChunkSize s) := by
    intro ls; induction ls with
    | nil => intro acc hAcc; exact hAcc
    | cons s tl ih =>
      intro acc hAcc
      simp only [List.foldl_cons]
      by_cases hsm : s < m
      · simp only [hsm, ↓reduceIte]
        apply ih
        intro x hx
        rw [Array.toList_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hAcc x h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact ⟨s, hsm, Or.inl rfl⟩
          · exact ⟨s, hsm, Or.inr rfl⟩
      · simp only [hsm, ↓reduceIte]; exact ih acc hAcc
  exact hGen (List.range' 0 16) #[] (fun _ h => by cases h) r hr

/-- Exact membership characterization of Matmul's chunk-BAR writes (`regChunkSlot s`, `s < m`). -/
theorem c5_matmul_chunkBars_mem (m : Nat) (wSlotExt : UInt32) (payloadOff : Nat → Nat) :
    let chunkBars := (List.range' 0 16).foldl (fun (acc : Array BarRegWrite) s =>
      if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
      else acc) #[]
    let dBars := chunkBars.flatMap (fun b =>
      (Array.range b.values.size).map (fun i => ({
        byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
        recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i)
      } : DecodedWrite)))
    ∀ w ∈ dBars.toList, ∃ s, s < m ∧ w.byteAddr = regChunkSlot s := by
  intro chunkBars dBars w hw
  rw [Array.toList_flatMap, List.mem_flatMap] at hw
  rcases hw with ⟨b, hb, hwB⟩
  have hGen : ∀ (ls : List Nat) (acc : Array BarRegWrite),
      (∀ x ∈ acc.toList, ∃ s, s < m ∧ x = { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }) →
      ∀ x ∈ (ls.foldl (fun (a : Array BarRegWrite) s =>
        if s < m then a.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        else a) acc).toList,
      ∃ s, s < m ∧ x = { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] } := by
    intro ls; induction ls with
    | nil => intro acc hAcc; exact hAcc
    | cons s tl ih =>
      intro acc hAcc
      simp only [List.foldl_cons]
      by_cases hsm : s < m
      · simp only [hsm, ↓reduceIte]
        apply ih
        intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hAcc x h1
        · exact ⟨s, hsm, rfl⟩
      · simp only [hsm, ↓reduceIte]; exact ih acc hAcc
  obtain ⟨s, hsm, rfl⟩ := hGen (List.range' 0 16) #[] (fun _ h => by cases h) b hb
  have hR1 : Array.range (#[wSlotExt] : Array UInt32).size = #[0] := rfl
  rw [hR1] at hwB
  simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_singleton] at hwB
  subst hwB; exact ⟨s, hsm, by simp [Nat.mul_zero, Nat.add_zero]⟩

/-- Membership invariant for Matmul's `allowed` chunk loop `for s in [:16]`. -/
theorem c5_matmul_allowedLoop_mem (writes : Array DecodedWrite) (m : Nat) (hm : m ≤ 16) (acc : Array Nat) :
    let res := forIn (m := Id) (List.range' 0 16) acc (fun s r =>
      if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
      else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
      else pure (.yield r))
    (∀ a ∈ acc.toList, a ∈ res.toList) ∧
    (∀ s, s < m → regChunkSlot s ∈ res.toList ∧ regChunkOffset s ∈ res.toList ∧ regChunkSize s ∈ res.toList) := by
  have hGen : ∀ (len start : Nat) (hB : start + len ≤ 16) (a0 : Array Nat),
      let r := forIn (m := Id) (List.range' start len) a0 (fun s r =>
        if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
        else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
        else pure (.yield r))
      (∀ a ∈ a0.toList, a ∈ r.toList) ∧
      (∀ s, start ≤ s → s < start + len → s < m → regChunkSlot s ∈ r.toList ∧ regChunkOffset s ∈ r.toList ∧ regChunkSize s ∈ r.toList) := by
    intro len; induction len with
    | zero => intro _ _ a0; exact ⟨fun _ h => h, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB a0
      simp only [List.range', List.forIn_cons]
      by_cases hsm : start < m
      · simp only [hsm, ↓reduceIte, pure, bind]
        have hN := ih (start + 1) (by omega) (a0 ++ #[regChunkSlot start, regChunkOffset start, regChunkSize start])
        refine ⟨fun a ha => hN.1 a (by rw [Array.toList_append, List.mem_append]; exact Or.inl ha), ?_⟩
        intro s h1 h2 hlt
        by_cases heq : s = start
        · subst heq
          refine ⟨hN.1 _ (by rw [Array.toList_append, List.mem_append]; exact Or.inr (by simp)),
                  hN.1 _ (by rw [Array.toList_append, List.mem_append]; exact Or.inr (by simp)),
                  hN.1 _ (by rw [Array.toList_append, List.mem_append]; exact Or.inr (by simp))⟩
        · exact hN.2 s (by omega) (by omega) hlt
      · simp only [hsm, ↓reduceIte]
        by_cases hc : (!true || (writes.find? (fun w => w.byteAddr == regChunkSlot start)).isSome) = true
        · simp only [hc, ↓reduceIte, pure, bind]
          have hN := ih (start + 1) (by omega) (a0.push (regChunkSlot start))
          exact ⟨fun a ha => hN.1 a (by rw [Array.toList_push, List.mem_append]; exact Or.inl ha),
            fun s h1 h2 hlt => hN.2 s (by omega) (by omega) hlt⟩
        · have hcF := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte, pure, bind]
          have hN := ih (start + 1) (by omega) a0
          exact ⟨hN.1, fun s h1 h2 hlt => hN.2 s (by omega) (by omega) hlt⟩
  have h0 := hGen 16 0 (by omega) acc
  exact ⟨h0.1, fun s hs => h0.2 s (Nat.zero_le _) (by omega) hs⟩

/-- Membership invariant for Matmul's `barAllowed` chunk loop `for s in [:m]`. -/
theorem c5_matmul_barAllowedLoop_mem (m : Nat) (acc : Array Nat) :
    let res := forIn (m := Id) (List.range' 0 m) acc (fun s r => pure (.yield (r.push (regChunkSlot s))))
    (∀ a ∈ acc.toList, a ∈ res.toList) ∧
    (∀ s, s < m → regChunkSlot s ∈ res.toList) := by
  have hGen : ∀ (len start : Nat) (a0 : Array Nat),
      let r := forIn (m := Id) (List.range' start len) a0 (fun s r => pure (.yield (r.push (regChunkSlot s))))
      (∀ a ∈ a0.toList, a ∈ r.toList) ∧
      (∀ s, start ≤ s → s < start + len → regChunkSlot s ∈ r.toList) := by
    intro len; induction len with
    | zero => intro _ a0; exact ⟨fun _ h => h, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start a0
      simp only [List.range', List.forIn_cons, pure, bind]
      have hN := ih (start + 1) (a0.push (regChunkSlot start))
      refine ⟨fun a ha => hN.1 a (by rw [Array.toList_push, List.mem_append]; exact Or.inl ha), ?_⟩
      intro s h1 h2
      by_cases heq : s = start
      · subst heq; exact hN.1 _ (by rw [Array.toList_push, List.mem_append]; exact Or.inr (by simp))
      · exact hN.2 s (by omega) (by omega)
  have h0 := hGen m 0 acc
  exact ⟨h0.1, fun s hs => h0.2 s (Nat.zero_le _) (by omega)⟩


theorem c5_forIn_list_congr {α β : Type} (xs : List α) (init : β)
    (f g : α → β → Except String (ForInStep β))
    (h : ∀ x b, f x b = g x b) :
    forIn (m := Except String) xs init f = forIn (m := Except String) xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, h a init]
    cases g a init with
    | error e => rfl
    | ok s =>
      cases s with
      | done b => rfl
      | yield b => exact ih b

theorem c5_forIn_list_eq_ok_of_congr {α β : Type} {xs : List α} {init out : β}
    {f g : α → β → Except String (ForInStep β)}
    (hg : forIn (m := Except String) xs init g = .ok out)
    (h : ∀ x b, f x b = g x b) :
    forIn (m := Except String) xs init f = .ok out :=
  (c5_forIn_list_congr xs init f g h).trans hg

theorem c5_forIn_range'_unit_ok (start len : Nat) (f : Nat → PUnit → Except String (ForInStep PUnit))
    (h : ∀ s, start ≤ s → s < start + len → f s () = .ok (.yield ())) :
    forIn (m := Except String) (List.range' start len) () f = .ok () := by
  induction len generalizing start with
  | zero => rfl
  | succ l ih =>
    simp only [List.range', List.forIn_cons, h start (Nat.le_refl _) (by omega), bind, Except.bind]
    exact ih (start + 1) (fun s h1 h2 => h s (by omega) (by omega))

theorem c5_forIn_except_pure {α β : Type} (xs : List α) (init : β) (g : α → β → β) :
    forIn (m := Except String) xs init (fun x s => pure (.yield (g x s))) =
      .ok (forIn (m := Id) xs init (fun x s => pure (.yield (g x s)))) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind]
    exact ih (g a init)

theorem c5_matmul_allowedLoop_except (writes : Array DecodedWrite) (m : Nat) (acc : Array Nat) :
    forIn (m := Except String) (List.range' 0 16) acc (fun s r =>
      if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
      else if false || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
      else pure (.yield r)) =
    .ok (forIn (m := Id) (List.range' 0 16) acc (fun s r =>
      if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
      else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
      else pure (.yield r))) := by
  have hGen : ∀ (len start : Nat) (a0 : Array Nat),
      forIn (m := Except String) (List.range' start len) a0 (fun s r =>
        if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
        else if false || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
        else pure (.yield r)) =
      .ok (forIn (m := Id) (List.range' start len) a0 (fun s r =>
        if s < m then pure (.yield (r ++ #[regChunkSlot s, regChunkOffset s, regChunkSize s]))
        else if !true || (writes.find? (fun w => w.byteAddr == regChunkSlot s)).isSome then pure (.yield (r.push (regChunkSlot s)))
        else pure (.yield r))) := by
    intro len; induction len with
    | zero => intro _ _; rfl
    | succ l ih =>
      intro start a0
      simp only [List.range', List.forIn_cons, Bool.not_true]
      by_cases hsm : start < m
      · simp only [hsm, ↓reduceIte, pure, Except.pure, bind, Except.bind]; exact ih (start + 1) _
      · simp only [hsm, ↓reduceIte]
        by_cases hc : (false || (writes.find? (fun w => w.byteAddr == regChunkSlot start)).isSome) = true
        · simp only [hc, ↓reduceIte, pure, Except.pure, bind, Except.bind]; exact ih (start + 1) _
        · have hcF := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]; exact ih (start + 1) _
  exact hGen 16 0 acc

theorem c5_forIn_array_unit_ok {α : Type} (arr : Array α) (f : α → PUnit → Except String (ForInStep PUnit))
    (h : ∀ w ∈ arr.toList, f w () = .ok (.yield ())) :
    forIn (m := Except String) arr () f = .ok () := by
  rw [← Array.forIn_toList]
  have hList : ∀ (xs : List α), (∀ w ∈ xs, f w () = .ok (.yield ())) →
      forIn (m := Except String) xs () f = .ok () := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro ha
      simp only [List.forIn_cons, ha a (List.Mem.head _), bind, Except.bind]
      exact ih (fun w hw => ha w (List.Mem.tail _ hw))
  exact hList arr.toList h

end Vane.Proofs.C5WholePass
