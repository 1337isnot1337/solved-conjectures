import Definitions.Def_Prove2MeErdosHerzogPiranianUnivalentSeries

open Prove2MeErdosHerzogPiranianUnivalentSeries

theorem Prove2MeErdosHerzogPiranianUnivalentSeries.exponent_obstruction :
    (∀ (f : ℂ → ℂ) (a : ℕ → ℂ) (E : Set ℕ),
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z)) →
      Set.InjOn f {z : ℂ | ‖z‖ < 1} →
      (∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M) →
      ¬ Summable (fun n : ℕ => ‖a n‖) →
      0 ∉ E → (∀ n : ℕ, 0 < n → a n ≠ 0 → n ∈ E) →
      DivergentReciprocals E ∧ (1 : ℝ) / 16 < upperShellDensity E ∧
      ¬ Summable (fun j : ℕ => shellMass E j / (2 : ℝ) ^ deficit E (j + 1))) ∧
    ∃ E : Set ℕ, 0 ∉ E ∧ 1 ∈ E ∧ E.Infinite ∧ DivergentReciprocals E ∧
      GapsTendToInfinity E ∧ upperShellDensity E = 0 := by sorry
