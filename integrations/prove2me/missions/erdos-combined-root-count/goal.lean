import Definitions.Def_Prove2MeErdosPolynomialPeaks

open Prove2MeErdosPolynomialPeaks

theorem Prove2MeErdosPolynomialPeaks.combined_root_count
    (t₁ c₁ : ℝ) (ht : 0 < t₁) (hc : 0 < c₁) :
    ∃ t₂ : ℝ, t₁ < t₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∀ P : Polynomial ℂ, P.natDegree = n →
      ∀ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi →
        HasCombinedCount P n θ (1 + c₁) t₁ t₂ →
        ‖P.eval (Real.cos θ : ℂ)‖ < intervalNorm P / 2 := by sorry
