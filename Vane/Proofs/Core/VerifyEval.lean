import Lean.Elab.Tactic.Simproc

/-!
# Head-first evaluation of `Except` programs with `simp`

The task verifiers are long `do` blocks in `Except String`. Plain `simp` simplifies the
continuation of every bind with its argument still abstract, before the bind's head is known;
on a block with many checks that work is repeated at every level. `exceptBindHead` makes `simp`
evaluate such a block in program order: it simplifies only the head `m` of `m >>= f`, continues
with `f a` when the head became `Except.ok a`, and otherwise stops there, leaving `f` untouched.
A proof that supplies too few facts therefore ends at the first check it could not decide.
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

end Vane.Proofs.Core
