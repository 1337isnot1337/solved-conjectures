import Definitions.Def_Prove2MeRuzsaSlowBases

open scoped Classical

open Prove2MeRuzsaSlowBases

theorem Prove2MeRuzsaSlowBases.stable (α : ℝ) (hα : 0 < α) (h1 : α ≤ 1) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * scale α n ≤ count A n ∧ count A n ≤ C * scale α n := by sorry
