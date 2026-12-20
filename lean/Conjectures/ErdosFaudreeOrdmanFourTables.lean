import Conjectures.ErdosFaudreeOrdmanFourRows

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem checked (t : ℕ) (ht : t < 6) : table t := by
  interval_cases t
  · exact table_zero
  all_goals decide +kernel

end
end ErdosFaudreeOrdmanRectangle.Four
