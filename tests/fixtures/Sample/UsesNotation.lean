import Sample.Notation

open Sample

theorem uses_op (a : Nat) : (a ⊞ 0) ⊞ 0 = a := by
  rw [myop_zero, myop_zero]

theorem by_cases_example (p : Prop) [Decidable p] (n : Nat) : n = n := by
  by_cases h : p
  · rfl
  · exact Eq.refl n

namespace Sample

-- `Shape` exists only as an (unelaborated) inductive, so this `open` cannot be fully
-- elaborated; the scoped notation from `Ops` must still be activated.
open Shape Ops

theorem uses_scoped_op (a : Nat) : a ⊠ 0 = a := myop_zero a

-- Mathlib-style set image builder and attribute with a direction marker
@[grind =, scoped my_attr =]
theorem set_image_builder : {n + 1 | n : Nat} = {m | ∃ n, n + 1 = m} := rfl

end Sample

-- `ψ₀` is a `local notation` of `Sample.Notation`, so here it is an ordinary identifier
theorem local_notation_does_not_leak (ψ₀ : Nat) : ψ₀ = ψ₀ := rfl

-- an unknown (generic) tactic must not swallow the next `| alt =>` of an inline `induction`
theorem inline_alternatives (n : Nat) : n + 0 = n := by
  induction n with | zero => simpa | succ k ih => ?_
  all_goals rfl
