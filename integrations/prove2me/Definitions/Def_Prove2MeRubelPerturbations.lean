import Mathlib

namespace Prove2MeRubelPerturbations

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def Perturbation (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g disc ∧ (∃ B : ℝ, ∀ z ∈ disc, ‖g z‖ ≤ B) ∧
    (∃ z ∈ disc, ∃ w ∈ disc, g z ≠ g w) ∧
    IntegrableOn (fun z => ‖deriv g z‖ ^ 2) disc volume

end

end Prove2MeRubelPerturbations
