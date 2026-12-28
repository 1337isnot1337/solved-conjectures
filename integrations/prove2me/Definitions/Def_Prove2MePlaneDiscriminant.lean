import Mathlib

namespace Prove2MePlaneDiscriminant

open MeasureTheory Filter

noncomputable section

def discriminant (E : Set ℂ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ E) ∧
    x = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖}

def capacity (E : Set ℂ) : ℝ :=
  sInf {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧
    x = discriminant E n ^ (1 / ((n : ℝ) * (n - 1)))}

end

end Prove2MePlaneDiscriminant
