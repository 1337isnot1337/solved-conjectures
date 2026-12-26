import Definitions.Def_Prove2MeErdos450DivisorWindows

open Prove2MeErdos450DivisorWindows

theorem Prove2MeErdos450DivisorWindows.uniform_density_and_log_threshold :
    (∃ c C H₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 < H₀ ∧
      ∀ n y : ℕ, 0 < n → 0 < y → H₀ ≤ windowScale n y →
        c * densityOrder (windowScale n y) ≤ openDensity n 0 y ∧
        openDensity n 0 y ≤ worstDensity n y ∧
        worstDensity n y ≤ C * densityOrder (windowScale n y) ∧
        ∀ x : ℝ, 0 ≤ x → halfOpenDensity n x y ≤ C * densityOrder (windowScale n y)) ∧
    (∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∃ Y : ℕ, IsWindowThreshold n ε Y ∧
            a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
            Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε) := by sorry
