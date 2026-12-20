import Conjectures.UlamTwoEnd
import Conjectures.UlamThreeOrder
import Conjectures.UlamMultiOrder

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

/-- The order of the worst minimum number of common parts for each
fixed number of triple systems. The constants may depend on k. -/
theorem triple_decompositions (hk : 2 ≤ k) : Order k (rate k) := by
  rcases eq_or_lt_of_le hk with e|e
  · subst k
    exact two_systems
  by_cases h : k = 3
  · subst k
    exact three_order
  exact multiple_systems (by omega)

end
end Ulam
