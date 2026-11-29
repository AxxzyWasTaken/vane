import Lean.Elab.Tactic.Simproc

/-!
# Head-first evaluation of `Except` programs with `simp`

The task verifiers are long `do` blocks in `Except String`. Plain `simp` simplifies the
continuation of every bind with its argument still abstract, before the bind's head is known;
on a block with many checks that work is repeated at every level. `exceptBindHead` makes `simp`
evaluate such a block in program order: it simplifies only the head `m` of `m >>= f`, continues
with `f a` when the head became `Except.ok a`, and otherwise stops there, leaving `f` untouched.
A proof that supplies too few facts therefore ends at the first check it could not decide.

`exceptIteHead` does the same for a check `if c then … else …` in `Except`: it simplifies only
the condition, continues with the branch it selects, and otherwise stops there, leaving both
branches untouched. Without it an undecided check is not an error: `simp` goes on through both
branches with nothing known, and fails much later on its step limit.
-/

namespace Vane.Proofs.Core

open Lean Meta Simp in
/-- `m >>= f` becomes `f a` when `m` simplifies to `Except.ok a`; otherwise the bind is kept,
    with `m` simplified and `f` untouched. -/
simproc_decl exceptBindHead (Bind.bind _ _) := fun e => do
  unless e.isAppOfArity ``Bind.bind 6 do return .continue
  let f := e.appArg!
  let r ← simp e.appFn!.appArg!
  let r' ← mkCongrFun (← mkCongrArg e.appFn!.appFn! r) f
  if r.expr.isAppOfArity ``Except.ok 3 then
    return .visit { r' with expr := (mkApp f r.expr.appArg!).headBeta }
  else
    return .done r'

open Lean Meta Simp in
/-- `if c then t else e` in `Except` becomes `t` or `e` when `c` simplifies to `True` or
    `False`; otherwise the `if` is kept with its condition simplified, and neither branch is visited. -/
simproc_decl exceptIteHead (ite _ _ _) := fun e => do
  unless e.isAppOfArity ``ite 5 do return .continue
  unless (e.getArg! 0).isAppOfArity ``Except 2 do return .continue
  let c := e.getArg! 1
  let r ← simp c
  if r.expr.isConstOf ``True then
    return .visit { expr := e.getArg! 3,
                    proof? := ← mkAppOptM ``ite_cond_eq_true
                      #[e.getArg! 0, c, e.getArg! 2, e.getArg! 3, e.getArg! 4, ← r.getProof] }
  else if r.expr.isConstOf ``False then
    return .visit { expr := e.getArg! 4,
                    proof? := ← mkAppOptM ``ite_cond_eq_false
                      #[e.getArg! 0, c, e.getArg! 2, e.getArg! 3, e.getArg! 4, ← r.getProof] }
  else
    -- Undecided: keep the `if` with its condition simplified, so the goal shows what is missing.
    let some inst ← synthInstance? (mkApp (mkConst ``Decidable) r.expr) | return .done { expr := e }
    let t := e.getArg! 3
    let el := e.getArg! 4
    let e' := mkAppN e.getAppFn #[e.getArg! 0, r.expr, inst, t, el]
    let pf ← mkAppOptM ``ite_congr #[e.getArg! 0, c, r.expr, t, el, t, el, e.getArg! 2, inst, ← r.getProof,
      ← withLocalDeclD `h r.expr fun h => do mkLambdaFVars #[h] (← mkEqRefl t),
      ← withLocalDeclD `h (mkNot r.expr) fun h => do mkLambdaFVars #[h] (← mkEqRefl el)]
    return .done { expr := e', proof? := pf }

end Vane.Proofs.Core
