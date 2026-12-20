import Conjectures.UlamOddDefs

/-! The partition order at uniformity five. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem five (ord : Order 2 (rate 2)) :
    Order 2 (fun n => n^(12/5:ℝ)/(log n)^(3/5:ℝ)) := by
  have identity : rate 2 = fun n => n^(12/5:ℝ)/(log n)^(3/5:ℝ) := by
    funext n
    norm_num [rate,arity]
  rwa [← identity]

end
end Ulam.Odd
