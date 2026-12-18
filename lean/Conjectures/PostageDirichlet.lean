import Conjectures.PostageProgression
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Postage
open Finset
noncomputable section

theorem primes_in_progressions : Dirichlet :=
  fun n _ _ hq ha => Nat.forall_exists_prime_gt_and_modEq n hq ha

end
end Postage
