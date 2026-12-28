import Definitions.Def_Prove2MeTaylorCentres

open Prove2MeTaylorCentres

open MeasureTheory Filter

theorem Prove2MeTaylorCentres.finite_exceptions (E : Finset ℂ) (hne : E.Nonempty) (he : ∀ w ∈ E, w ∈ disc) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ (↑E : Set ℂ) := by sorry
