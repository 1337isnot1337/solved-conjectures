import Definitions.Def_Prove2MePlanarAngleTails

open Prove2MePlanarAngleTails

theorem Prove2MePlanarAngleTails.two_orders :
    ∃ F G : ℝ → ℝ,
      (∀ α : ℝ, 0 < α → α < Real.pi →
        IsLimitOfMinima (fun θ => α < θ) (F α) ∧
        IsLimitOfMinima (fun θ => θ < α) (G α)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ ε : ℝ, 0 < ε → ε < Real.pi / 3 →
          c * Real.rpow 4 (-(Real.pi / ε)) ≤ F (Real.pi - ε) ∧
          F (Real.pi - ε) ≤ C * Real.rpow 4 (-(Real.pi / ε)) ∧
          c * ε ≤ G ε ∧ G ε ≤ C * ε := by sorry
