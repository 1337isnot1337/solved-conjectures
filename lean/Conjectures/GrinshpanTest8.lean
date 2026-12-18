import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test8 : (∀ j : Fin 152, verify 8 j (17889/33280) = true) ∧
    repaired 8 1 = 17889/33280 := by decide +kernel

end
end Grinshpan.Scalar
