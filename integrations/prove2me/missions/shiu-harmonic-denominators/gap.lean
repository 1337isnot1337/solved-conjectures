import Definitions.Def_Prove2MeShiuDenominators

theorem Prove2MeShiuDenominators.multiplicative_gaps (K : ℕ) (hK : 3 ≤ K) (B : ℝ) :
    ∃ R : ℝ, B < R ∧ ∀ n : ℕ, 2 * R ≤ (n : ℝ) → (n : ℝ) ≤ (K : ℝ) * R →
      Prove2MeShiuDenominators.denominator n < Prove2MeShiuDenominators.commonMultiple n := by sorry
