import Definitions.Def_Prove2MeErdosReveszLocalTimeHistogram

open Prove2MeErdosReveszLocalTimeHistogram

theorem Prove2MeErdosReveszLocalTimeHistogram.liminf_eq_half_almost_surely :
    ∀ᵐ ω ∂fairBits, ∀ ε : ℝ, 0 < ε →
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1 : ℝ) / 2 - ε < scaledMaximum ω n) ∧
      (∀ N : ℕ, 3 ≤ N → ∃ n : ℕ, N ≤ n ∧ scaledMaximum ω n < (1 : ℝ) / 2 + ε) := by sorry
