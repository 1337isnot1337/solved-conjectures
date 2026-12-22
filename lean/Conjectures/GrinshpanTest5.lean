import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test5 : (∀ j : Fin 95, verify 5 j (259979/315000) = true) ∧
    repaired 5 1 = 259979/315000 := by decide +kernel

end
end Grinshpan.Scalar
