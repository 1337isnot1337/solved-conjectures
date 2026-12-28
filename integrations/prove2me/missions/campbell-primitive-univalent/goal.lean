import Definitions.Def_Prove2MeCampbellPrimitive

open Prove2MeCampbellPrimitive

theorem Prove2MeCampbellPrimitive.nonnormal : DifferentiableOn ℂ primitive halfPlane ∧ primitive 0 = 0 ∧
    DifferentiableOn ℂ (deriv primitive) halfPlane ∧
    Set.InjOn (deriv primitive) halfPlane ∧
    ∀ M : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧
      M < (1 - ‖z‖^2) * ‖deriv primitive z‖ / (1 + ‖primitive z‖^2) := by sorry
