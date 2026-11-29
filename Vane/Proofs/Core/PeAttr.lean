import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# The `pe_blocks` simp set

`simp only [pe_blocks]` unfolds the register writes of a PE task (`pePlain`, `peBar`,
`peTaskWrites` and the blocks they are built from, see `PeLower` and `PeWrites`) to explicit
lists, so that a statement about a fixed kind of task (one-source or two-source, direct or
staged, a given op) becomes a statement about a concrete list of writes.
-/

/-- Unfolds the register writes of a PE task to explicit lists. -/
register_simp_attr pe_blocks
