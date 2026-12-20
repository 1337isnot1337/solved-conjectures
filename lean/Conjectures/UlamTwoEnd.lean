import Conjectures.UlamTwoOrder
import Conjectures.UlamCommon

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

/-- Every pair admits a partition at the stated scale, and some pairs
require that many pieces, up to positive absolute constants. -/
theorem two_systems : Order 2 (rate 2) :=
  two_order embedding (Pairs.small_pairs embedding)

end
end Ulam
