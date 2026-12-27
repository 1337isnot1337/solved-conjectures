import Definitions.Def_Prove2MeErdosLinialMoran

open Prove2MeErdosLinialMoran

theorem Prove2MeErdosLinialMoran.sharp_displacement_threshold :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 0 < k₀ ∧
      ∀ k : ℕ, k₀ ≤ k → ∃ N : ℕ,
        IsGreatest {n : ℕ | 0 < n ∧ n ≤ dihedralRadius n + k} N ∧
        |(N : ℝ) - ((k : ℝ) * ((k : ℝ) - 1) +
          2 * Real.sqrt 2 * (k : ℝ) ^ (1 / 4 : ℝ))| ≤ C := by sorry
