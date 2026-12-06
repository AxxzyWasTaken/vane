module

public section

/-!
# Lightweight Polymorphic Proof Helpers

Zero-import, pure-theorem inversion lemmas for `Option`, `Except`, `Bool`, `BEq`, and `List`
patterns that recur across translation-validation and static-verifier soundness proofs.
-/

namespace Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Option / Except Equality & Uniqueness
-- ============================================================================

theorem some_eq_of_eq_some {α : Type} {x : Option α} {a b : α}
    (h1 : x = some a) (h2 : x = some b) : a = b :=
  Option.some.inj (h1.symm.trans h2)

theorem ok_eq_of_eq_ok {ε α : Type} {x : Except ε α} {a b : α}
    (h1 : x = .ok a) (h2 : x = .ok b) : a = b :=
  Except.ok.inj (h1.symm.trans h2)

theorem except_pure_ok {ε α : Type} {a b : α}
    (h : (pure a : Except ε α) = .ok b) : a = b :=
  Except.ok.inj h

-- ============================================================================
-- 2. Option Inversion
-- ============================================================================

theorem option_dite_some {p : Prop} [Decidable p] {α : Type} {f : p → Option α} {b : α}
    (h : (if hp : p then f hp else none) = some b) :
    ∃ hp : p, f hp = some b := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h; cases h

-- ============================================================================
-- 3. Except Monadic & Guard Inversion (Polymorphic in Error Type `ε`)
-- ============================================================================

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_bind_pure_ok {ε α β : Type} {a : α} {k : α → Except ε β} {b : β}
    (h : ((pure a : Except ε α) >>= k) = .ok b) : k a = .ok b :=
  h

theorem except_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem except_ite_err_ok {ε α : Type} {c : Bool} {e : ε} {a b : α}
    (h : (if c = true then Except.error e else Except.ok a) = .ok b) :
    c = false ∧ a = b := by
  cases c with
  | true => cases h
  | false => cases h; exact ⟨rfl, rfl⟩

theorem except_ite_throw_ok {ε α : Type} {c : Bool} {e : ε} {k : Unit → Except ε α} {r : α}
    (h : (if c = true then (throw e >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

theorem except_ite_prop_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε α} {r : α}
    (h : (if p then (throw e >>= k) else k ()) = .ok r) :
    ¬ p ∧ k () = .ok r := by
  by_cases hp : p
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem except_ite_throw_2 {ε β : Type} {c1 c2 : Bool} {e1 e2 : ε} {k : Except ε β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := except_ite_throw_ok h
  have ⟨h2, h⟩ := except_ite_throw_ok h
  exact ⟨h1, h2, h⟩

theorem except_ite_throw_3 {ε β : Type} {c1 c2 c3 : Bool} {e1 e2 e3 : ε} {k : Except ε β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := except_ite_throw_ok h
  have ⟨h2, h3, h⟩ := except_ite_throw_2 h
  exact ⟨h1, h2, h3, h⟩

theorem except_bind_2 {ε α1 α2 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {k : α1 → α2 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; k x1 x2) = .ok b) :
    ∃ x1 x2, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ k x1 x2 = .ok b := by
  obtain ⟨x1, h1, h⟩ := except_bind_ok h
  obtain ⟨x2, h2, h⟩ := except_bind_ok h
  exact ⟨x1, x2, h1, h2, h⟩

theorem except_bind_3 {ε α1 α2 α3 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {k : α1 → α2 → α3 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; k x1 x2 x3) = .ok b) :
    ∃ x1 x2 x3, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ k x1 x2 x3 = .ok b := by
  obtain ⟨x1, h1, h⟩ := except_bind_ok h
  obtain ⟨x2, x3, h2, h3, h⟩ := except_bind_2 h
  exact ⟨x1, x2, x3, h1, h2, h3, h⟩

theorem except_bind_4 {ε α1 α2 α3 α4 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {k : α1 → α2 → α3 → α4 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; k x1 x2 x3 x4) = .ok b) :
    ∃ x1 x2 x3 x4, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ k x1 x2 x3 x4 = .ok b := by
  obtain ⟨x1, h1, h⟩ := except_bind_ok h
  obtain ⟨x2, x3, x4, h2, h3, h4, h⟩ := except_bind_3 h
  exact ⟨x1, x2, x3, x4, h1, h2, h3, h4, h⟩

theorem except_bind_5 {ε α1 α2 α3 α4 α5 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {m5 : α1 → α2 → α3 → α4 → Except ε α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; k x1 x2 x3 x4 x5) = .ok b) :
    ∃ x1 x2 x3 x4 x5, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ k x1 x2 x3 x4 x5 = .ok b := by
  obtain ⟨x1, h1, h⟩ := except_bind_ok h
  obtain ⟨x2, x3, x4, x5, h2, h3, h4, h5, h⟩ := except_bind_4 h
  exact ⟨x1, x2, x3, x4, x5, h1, h2, h3, h4, h5, h⟩

theorem except_bind_6 {ε α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {m5 : α1 → α2 → α3 → α4 → Except ε α5} {m6 : α1 → α2 → α3 → α4 → α5 → Except ε α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; let x6 ← m6 x1 x2 x3 x4 x5; k x1 x2 x3 x4 x5 x6) = .ok b) :
    ∃ x1 x2 x3 x4 x5 x6, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ m6 x1 x2 x3 x4 x5 = .ok x6 ∧ k x1 x2 x3 x4 x5 x6 = .ok b := by
  obtain ⟨x1, h1, h⟩ := except_bind_ok h
  obtain ⟨x2, x3, x4, x5, x6, h2, h3, h4, h5, h6, h⟩ := except_bind_5 h
  exact ⟨x1, x2, x3, x4, x5, x6, h1, h2, h3, h4, h5, h6, h⟩

/-- Peel a conditional double guard `if c then (if c1 then throw e1; if c2 then throw e2)` before join point `k`. -/
theorem except_ite_throw2_guard_ok {ε β : Type} {c c1 c2 : Bool} {e1 e2 : ε}
    {k : Unit → Except ε β} {r : β}
    (h : (if c = true then
            (if c1 = true then ((throw e1 : Except ε Unit) >>= fun _ => if c2 = true then (throw e2 >>= k) else k ())
             else if c2 = true then (throw e2 >>= k) else k ())
          else k ()) = .ok r) :
    k () = .ok r := by
  cases c with
  | false => exact h
  | true =>
    cases c1 with
    | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false => exact (except_ite_throw_ok h).2

/-- Peel a pure state-update branch `if c then k () a1 else k () a2` when `a` is irrelevant to downstream goals. -/
theorem except_ite_state_ok {ε σ β : Type} {c : Bool} {a1 a2 : σ}
    {k : Unit → σ → Except ε β} {r : β}
    (h : (if c = true then k () a1 else k () a2) = .ok r) :
    ∃ a, k () a = .ok r := by
  cases c <;> exact ⟨_, h⟩

/-- Peel a 2-level nested state-update branch `if c1 then k () a1 else if c2 then k () a2 else k () a3`. -/
theorem except_ite2_state_ok {ε σ β : Type} {c1 c2 : Bool} {a1 a2 a3 : σ}
    {k : Unit → σ → Except ε β} {r : β}
    (h : (if c1 = true then k () a1 else if c2 = true then k () a2 else k () a3) = .ok r) :
    ∃ a, k () a = .ok r := by
  cases c1
  · cases c2 <;> exact ⟨_, h⟩
  · exact ⟨_, h⟩

-- ============================================================================
-- 4. List Filter / Map Membership Helpers
-- ============================================================================

theorem mem_map_filter_iff {α β : Type} {xs : List α} {p : α → Bool} {f : α → β} {y : β} :
    y ∈ (xs.filter p).map f ↔ ∃ x ∈ xs, p x = true ∧ f x = y := by
  grind

theorem mem_map_map_filter_iff {α β γ : Type} {xs : List α} {p : α → Bool}
    {f : α → β} {g : β → γ} {z : γ} :
    z ∈ ((xs.filter p).map f).map g ↔ ∃ x ∈ xs, p x = true ∧ g (f x) = z := by
  grind

end Vane.Proofs.ProofHelpers
