import Conjectures.GrinshpanRepair

namespace Grinshpan.Scalar
open Finset
noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem test6 : (∀ j : Fin 114, verify 6 j (269987/384912) = true) ∧
    repaired 6 1 = 269987/384912 := by decide +kernel

end
end Grinshpan.Scalar
