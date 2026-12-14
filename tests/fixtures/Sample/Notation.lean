namespace Sample

def myop (a b : Nat) : Nat := a + b

/-- Custom infix operator defined by this repository. -/
infixl:65 " ⊞ " => myop

theorem myop_zero (a : Nat) : a ⊞ 0 = a := rfl

end Sample

/-- Needs a Mathlib-only elaborator API: cannot be loaded without building dependencies. -/
elab "needs_mathlib_tac" : tactic => Mathlib.Tactic.doesNotExist
