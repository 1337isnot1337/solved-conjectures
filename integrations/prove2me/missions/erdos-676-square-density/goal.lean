import Definitions.Def_Prove2MeSquareHitCounts

open Prove2MeSquareHitCounts

theorem Prove2MeSquareHitCounts.concentration (a₀ : ℕ) (ha : 1 ≤ a₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Finset ℕ) (w : ℕ → ℕ) (X : ℕ) (η : ℝ),
      (∀ m ∈ I, 2 ≤ m ∧ w m ≤ m ^ 2) → 0 < X → 1 ≤ mass I w →
      0 < η → η ≤ 1 →
      tailProb a₀ I w X η ≤ K / η ^ 2 * (Real.log (2 + mass I w) / mass I w +
        (∑ m ∈ I, (w m : ℝ)) ^ 2 / ((X : ℝ) * mass I w ^ 2)) := by sorry
