import Mathlib

theorem Prove2MeHarmonicOvershoots.uniform_divergence (η : ℝ) (hη : 0 < η) (T : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m →
      T < (n : ℝ)^2 * (Real.log n / Real.log (Real.log n)) ^ (2 + η) *
        |(∑ k ∈ Finset.Icc n m, (1 : ℝ) / k) - 1| := by sorry
