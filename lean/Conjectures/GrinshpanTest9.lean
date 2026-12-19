import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test9 : (∀ j : Fin 171, verify 9 j (19309729/40153320) = true) ∧
    repaired 9 1 = 19309729/40153320 := by decide +kernel

end
end Grinshpan.Scalar
