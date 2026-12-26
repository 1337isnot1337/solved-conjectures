import Definitions.Def_Prove2MeErdosReveszFavourites

open Filter Prove2MeErdosReveszFavourites
open scoped Topology

theorem Prove2MeErdosReveszFavourites.cubic_log_order_almost_surely_and_in_mean :
    (∀ n : ℕ, MeasureTheory.Integrable (fun ω => (distinctCount ω n : ℝ)) fairBits) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (∫ ω, (distinctCount ω n : ℝ) ∂fairBits) ∈
        Set.Icc (a * (Real.log (n : ℝ)) ^ 3) (b * (Real.log (n : ℝ)) ^ 3)) ∧
    (∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ᵐ ω ∂fairBits, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        (distinctCount ω n : ℝ) ∈
          Set.Icc (c * (Real.log (n : ℝ)) ^ 3) (C * (Real.log (n : ℝ)) ^ 3)) ∧
    (∀ᵐ ω ∂fairBits,
      Tendsto (fun n : ℕ =>
        Real.log (distinctCount ω n : ℝ) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 (3 : ℝ))) := by sorry
