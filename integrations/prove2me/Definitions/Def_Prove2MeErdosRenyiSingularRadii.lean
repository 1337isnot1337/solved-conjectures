import Mathlib

namespace Prove2MeErdosRenyiSingularRadii

/-- The series starts at exponent n 1 with coefficient 1. -/
noncomputable def harmonicTerm (n : ℕ → ℕ) (k : ℕ) (z : ℂ) : ℂ :=
  z ^ n (k + 1) / ((k : ℂ) + 1)

/-- Infimum of the gap roots over positive indices separated by more than m. -/
noncomputable def gapRootInf (n : ℕ → ℕ) (m : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ j k : ℕ, 0 < j ∧ j + m < k ∧
    x = Real.rpow ((n k : ℝ) - (n j : ℝ)) (1 / ((k : ℝ) - (j : ℝ)))}

/-- Unboundedness in every open sector around the direction ξ inside the unit disc. -/
def IsSingularRadius (G : ℂ → ℂ) (ξ : ℂ) : Prop :=
  ‖ξ‖ = 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u - ξ‖ < ε ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ B < ‖G ((r : ℂ) * u)‖

end Prove2MeErdosRenyiSingularRadii
