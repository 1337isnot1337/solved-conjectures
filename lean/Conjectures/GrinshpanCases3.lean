import Conjectures.GrinshpanScalar

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem cases3 : (∀ j : Fin 35, check 3 j (6894377/8631360) = true) ∧
    test 3 34 = 6894377/8631360 := by decide +kernel

end
end Grinshpan.Scalar
