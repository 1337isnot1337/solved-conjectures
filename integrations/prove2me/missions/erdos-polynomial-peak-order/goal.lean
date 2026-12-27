import Definitions.Def_Prove2MeErdosPolynomialPeaks

open Prove2MeErdosPolynomialPeaks

theorem Prove2MeErdosPolynomialPeaks.sharp_peak_order
    (t₁ d : ℝ) (ht : 0 < t₁) (hd : 0 < d) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ t₁ < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∀ n : ℕ, 0 < n → ∀ P : Polynomial ℂ, P ≠ 0 → P.natDegree ≤ n →
        ∀ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi → HasCombinedCount P n θ d t₁ R →
          ‖P.eval (Real.cos θ : ℂ)‖ ≤ C * peakScale d R * intervalNorm P) ∧
      (∀ n : ℕ, R * Real.sqrt R ≤ (n : ℝ) →
        ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = n ∧ P.roots.Nodup ∧
          (∀ z ∈ P.roots, z.im = 0 ∧ z.re ∈ Set.Ioo (-1) 1) ∧
          HasCombinedCount P n (Real.pi / 2) d t₁ R ∧
          c * peakScale d R * intervalNorm P ≤ ‖P.eval 0‖) := by sorry
