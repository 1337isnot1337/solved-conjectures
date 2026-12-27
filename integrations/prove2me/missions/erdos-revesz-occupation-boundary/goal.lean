import Definitions.Def_Prove2MeErdosReveszOccupation

open Filter Prove2MeErdosReveszOccupation

theorem Prove2MeErdosReveszOccupation.exact_visit_count_integral_test
    (g : ℝ → ℝ) (hg : boundaryProfile g) (C : ℝ) (hC : 0 ≤ C)
    (r : ℕ → ℕ) (hr : ∀ n : ℕ, 1 ≤ r n) :
    let below : Prop := ∀ᶠ n : ℕ in atTop,
      (r n : ℝ) ≤ Real.sqrt ((n : ℝ) * g n) + C * Real.sqrt ((n : ℝ) / g n)
    let above : Prop := ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) * g n) - C * Real.sqrt ((n : ℝ) / g n) ≤ (r n : ℝ)
    (¬ finiteTailIntegral g → below →
      ∀ᵐ ω ∂fairBits, ∀ m N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ siteCount ω n (r n)) ∧
    (finiteTailIntegral g → above →
      ∀ᵐ ω ∂fairBits, ∀ᶠ n : ℕ in atTop, siteCount ω n (r n) = 0) ∧
    (below → above →
      ∀ᵐ ω ∂fairBits, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ siteCount ω n (r n) = 0) := by sorry
