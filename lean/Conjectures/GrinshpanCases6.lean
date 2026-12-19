import Conjectures.GrinshpanScalar

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem cases6 : (∀ j : Fin 114, check 6 j (29/250) = true) ∧
    test 6 0 = 29/250 := by decide +kernel

end
end Grinshpan.Scalar
