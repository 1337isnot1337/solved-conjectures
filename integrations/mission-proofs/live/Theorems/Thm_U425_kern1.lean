-- Prove2Me statement interface only. The proof is linked in SUPPORT.md.
-- https://prove2.me/theorems/c7a3fb91-f5dd-599e-9fd6-da5a7f5c5f73?view=graph (Apache-2.0).
import Mathlib
import Definitions.Def_Prove2MeRestrictedBases
set_option autoImplicit false

namespace U425

theorem kern1 (x : ℝ) (h : |x| ≤ 1/2) :
    0 < x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x) ∧
    29/1000 + (833/25000 + |x * (Real.cos (9/2*x) + 17/50)|)^2 ≤
      (x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x))^2 := by sorry

end U425
