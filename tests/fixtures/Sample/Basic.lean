import Mathlib.Data.Real.Basic

/-! Fixture exercising many syntactic forms. -/

namespace Sample

open Nat Real

variable {α : Type*} [CommRing α] (x : α)

/-- A predicate. -/
def P (n : ℕ) : Prop := n ≥ 0

theorem base_case : P 0 := Nat.zero_le _

lemma lemma_A {n : ℕ} (ih : P n) : P (n + 1) := Nat.zero_le _

theorem lemma_B (n : ℕ) (h : P (n + 1)) : P (n + 1) := h

theorem example_ind (n : ℕ) : P n := by
  induction n with
  | zero =>
      exact base_case
  | succ n ih =>
      have h := lemma_A ih
      exact lemma_B n h

@[simp] theorem uses_mathlib (a b : ℝ) (hab : a ≤ b) : |a - b| = b - a := by
  rw [abs_sub_comm]
  obtain ⟨c, hc⟩ | h := le_or_lt a b
  · rcases h with ⟨d, rfl⟩
    simp only [abs_of_nonneg] at hab ⊢
    linarith [hab, sq_nonneg (a - b)]
  · by_cases hx : a = 0
    · field_simp
      nlinarith
    · norm_num at h
  constructor
  case left => intro y ⟨z, hz⟩; exact hz.trans (le_refl _)
  next u => use 1, 2

example (s : Set ℕ) : s ⊆ {x | x ∈ s} ∧ ∑ i ∈ Finset.range 3, i = 3 := by
  refine ⟨fun x hx => ?_, by decide⟩
  suffices h : x ∈ s by exact h
  calc x = x := rfl
    _ ∈ s := hx

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem match_term (n : ℕ) : n = n :=
  match n with
  | 0 => rfl
  | k + 1 => by cases' k with m <;> rfl

structure Point where
  x : ℕ
  y : ℕ := 0

inductive Color
  | red | green
  | blue : Color

instance : Inhabited Point := ⟨⟨0, 0⟩⟩

theorem exists_thm : ∃ n : ℕ, ∀ m > n, ∃! k, k = m := by
  induction' 3 with q hq
  set y := 3 with hy
  choose f hf using foo
  simp [-Nat.add_comm, ← Nat.mul_comm]
  generalize hg : 2 + 2 = z
  exact ⟨0, fun m hm => ⟨m, rfl, fun k hk => hk⟩⟩

open Nat in
theorem with_open : succ 0 = 1 := rfl

end Sample

section Foo
variable (n : ℕ)
local notation "𝔽" n => Fin n
def useNotation : 𝔽 3 := 0
theorem broken (n : ℕ) : n = n := by
  frobnicate %% nonsense ]]
  rfl
end Foo
