import Definitions.Def_Prove2MeErdosLinialMoran

open Prove2MeErdosLinialMoran

theorem Prove2MeErdosLinialMoran.reversal_equality_count :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 0 < X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        |(Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ dihedralRadius n = cyclicRadius n} : ℝ) -
          (8 * Real.sqrt 2 / 5) * (X : ℝ) ^ (5 / 8 : ℝ)| ≤
            C * Real.sqrt (X : ℝ) := by sorry
