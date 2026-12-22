/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Strict/Providers/Percolation/HalfLeBondCriticalProb.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.LatticeBridge
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.CriticalLowerBound

/-! # Harris's lower bound on the FPPVariance planar bond threshold -/

namespace AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb

/-- Harris's lower bound, for the critical probability `CurvatureVariance.bondCriticalProb 1` of
FPP-variance. -/
theorem half_le_bondCriticalProb :
    (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 := by
  rw [AhlbergHoffman.Strict.Percolation.bondCriticalProb_eq_criticalProb]
  exact AhlbergHoffman.Strict.Percolation.half_le_criticalProb_Z2_holds

end AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb
