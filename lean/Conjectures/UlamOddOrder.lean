import Conjectures.UlamOddEnvelope
import Conjectures.UlamOddPartition

/-! Matching upper and lower bounds for the worst minimum number of parts derived from uniform bounds on common pieces. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

theorem order {d : ℕ} (hd : 2 ≤ d) (lo : Lower d) (ex : Examples d) : Order d (rate d) := by
  obtain ⟨c,hc,below⟩ := required hd ex
  obtain ⟨C,hC,above⟩ := sufficient hd lo
  exact ⟨c,C,hc,hC,above.and below⟩

end
end Ulam.Odd
