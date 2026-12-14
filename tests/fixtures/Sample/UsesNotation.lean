import Sample.Notation

open Sample

theorem uses_op (a : Nat) : (a ⊞ 0) ⊞ 0 = a := by
  rw [myop_zero, myop_zero]

theorem by_cases_example (p : Prop) [Decidable p] (n : Nat) : n = n := by
  by_cases h : p
  · rfl
  · exact Eq.refl n
