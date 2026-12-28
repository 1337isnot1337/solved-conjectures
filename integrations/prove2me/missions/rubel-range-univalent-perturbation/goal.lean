import Definitions.Def_Prove2MeRubelPerturbations

open Prove2MeRubelPerturbations

open MeasureTheory Filter

theorem Prove2MeRubelPerturbations.omitted_area : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ (∀ z ∈ disc, deriv f z ≠ 0) ∧
    f '' disc = Set.univ ∧ ∀ g : ℂ → ℂ, Perturbation g →
      volume (((f + g) '' disc)ᶜ) = ⊤ := by sorry
