import Conjectures.GrinshpanScalar
import Conjectures.GrinshpanCauchy

namespace Grinshpan.Scalar
open Finset
noncomputable section


def corrected (p j : ℕ) : ℚ := d p j * test p j

/-- The multiplier in (14) must change by a factor of d. The original
finite comparison holds at this input but does not pay the derivative
cost. -/
theorem obstruction :
    test 3 0 = 23/48 ∧ corrected 3 0 = 23/16 ∧ 1 < corrected 3 0 := by
  decide +kernel

theorem obstruction_four :
    test 4 0 = 115/432 ∧ corrected 4 0 = 115/108 ∧ 1 < corrected 4 0 := by
  decide +kernel

end
end Grinshpan.Scalar
