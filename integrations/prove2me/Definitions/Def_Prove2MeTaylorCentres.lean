import Mathlib

namespace Prove2MeTaylorCentres

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def centers (f : ℂ → ℂ) : Set ℂ :=
  {w | w ∈ disc ∧ ∃ a : ℕ → ℂ, Summable (fun n => ‖a n‖) ∧
    ∀ z ∈ disc, HasSum (fun n => a n * z^n)
      (f ((z-w) / (1 - (star w) * z)))}

end

end Prove2MeTaylorCentres
