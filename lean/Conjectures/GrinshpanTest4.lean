import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test4 : (∀ j : Fin 76, verify 4 j (26813/26880) = true) ∧
    repaired 4 1 = 26813/26880 := by decide +kernel

end
end Grinshpan.Scalar
