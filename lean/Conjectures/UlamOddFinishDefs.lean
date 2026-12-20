import Conjectures.UlamOddViewTarget
import Conjectures.UlamOddAlignDefs

namespace Ulam.Odd.Low
open Finset Real Duo
open scoped Classical
noncomputable section

variable {d n : ℕ}

def budget (d : ℕ) : ℕ := (2*d+11)*(d+2)

def coeff (d : ℕ) : ℝ := 8 + (arity d:ℝ)^(d+1) + 2*price d

theorem coeff_one (d : ℕ) : 1 ≤ coeff d := by
  unfold coeff
  linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) (arity d)) (d+1),
    Nat.cast_nonneg (α:=ℝ) (price d)]

end
end Ulam.Odd.Low
