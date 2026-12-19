import Conjectures.GrinshpanScalar

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem cases4 : (∀ j : Fin 76, check 4 j (115/432) = true) ∧
    test 4 0 = 115/432 := by decide +kernel

end
end Grinshpan.Scalar
