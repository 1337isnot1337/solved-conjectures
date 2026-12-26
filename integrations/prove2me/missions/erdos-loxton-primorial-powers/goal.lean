import Definitions.Def_Prove2MeErdosLoxton

open Prove2MeErdosLoxton

theorem Prove2MeErdosLoxton.primorial_power_lower_bound (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (firstPrimeProduct h : ℝ) ^ δ ≤ (chainSumCount (firstPrimeProduct h) : ℝ) := by sorry
