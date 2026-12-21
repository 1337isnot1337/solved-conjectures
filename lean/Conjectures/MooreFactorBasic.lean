import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Arithmetic conditions on one factor's distinct real roots. -/

namespace MooreGap.Factor
open Finset
noncomputable section

structure Valid (S : Finset ℝ) : Prop where
  nonempty : S.Nonempty
  trace : ∃ z : ℤ, ∑ x ∈ S, x = (z:ℝ)
  discr : 1 ≤ ∏ x ∈ S, ∏ y ∈ S.erase x, |x-y|

end
end MooreGap.Factor
