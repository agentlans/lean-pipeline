namespace Sample

def myop (a b : Nat) : Nat := a + b

/-- Custom infix operator defined by this repository. -/
infixl:65 " ⊞ " => myop

theorem myop_zero (a : Nat) : a ⊞ 0 = a := rfl

inductive Shape where
  | dot

namespace Ops

/-- Scoped notation: only usable after `open Sample.Ops` (or `open Ops` inside `Sample`). -/
scoped infixl:65 " ⊠ " => myop

end Ops

end Sample

/-- Needs a Mathlib-only elaborator API: cannot be loaded without building dependencies. -/
elab "needs_mathlib_tac" : tactic => Mathlib.Tactic.doesNotExist

/-- File-local notation: must not leak into importing files. -/
local notation "ψ₀" => (0 : Nat)
