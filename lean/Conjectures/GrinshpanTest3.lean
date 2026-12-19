import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test3 : (∀ j : Fin 35, verify 3 j (95/96) = true) ∧
    repaired 3 0 = 95/96 := by decide +kernel

end
end Grinshpan.Scalar
