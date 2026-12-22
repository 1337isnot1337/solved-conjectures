import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test7 : (∀ j : Fin 133, verify 7 j (716803/1177176) = true) ∧
    repaired 7 1 = 716803/1177176 := by decide +kernel

end
end Grinshpan.Scalar
