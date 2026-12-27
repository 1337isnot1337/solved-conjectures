-- Prove2Me statement interface only. The proof is linked in SUPPORT.md.
-- https://prove2.me/theorems/9dc51235-7578-56d2-adf4-7fc710dfa1b1?view=graph (Apache-2.0).
import Mathlib
import Definitions.Def_Prove2MeRestrictedBases
set_option autoImplicit false

namespace U425

theorem kern2 (x t : ℝ) (h : |x| ≤ 1) (ht : 6 ≤ t) :
    (x * Real.cos (9/2*x) - 2/9 * Real.sin (9/2*x))^2 ≤
      14/25 * ((1 - Real.cos (9/2*x)) - (9/2/t)^2 * (1 - Real.cos (t*x))) := by sorry

end U425
