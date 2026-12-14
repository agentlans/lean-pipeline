import Sample.Basic
import Sample.AttrNotation

namespace Sample.Other

open Sample Red Term in
theorem uses_attr_notation (a : Nat) : a ⭢βᶠ a := rfl

open Sample.Dagger in
theorem uses_scoped_ns (a : Nat) : a† = a + 1 := rfl

theorem uses_notation3 : ∃₃ n : Nat, n = 0 := ⟨0, rfl⟩

open Sample.Gamma in
theorem uses_scoped_notation3 : Γ₀(1, 2) = 3 := rfl

end Sample.Other
