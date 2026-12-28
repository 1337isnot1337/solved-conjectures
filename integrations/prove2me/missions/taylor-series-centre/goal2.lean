import Definitions.Def_Prove2MeTaylorCentres

open Prove2MeTaylorCentres

open MeasureTheory Filter

theorem Prove2MeTaylorCentres.univalent_example : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ Set.InjOn f disc ∧
    (∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B) ∧ 0 ∈ centers f ∧ volume (centers f) = 0 := by sorry
