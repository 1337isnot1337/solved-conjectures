import Conjectures.GrinshpanScalar

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem cases5 : (∀ j : Fin 95, check 5 j (539/3200) = true) ∧
    test 5 0 = 539/3200 := by decide +kernel

end
end Grinshpan.Scalar
