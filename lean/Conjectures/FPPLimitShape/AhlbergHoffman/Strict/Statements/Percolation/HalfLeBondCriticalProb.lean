/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Strict/Statements/Percolation/HalfLeBondCriticalProb.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb

/-!
# `half_le_bondCriticalProb`

Source: `sources/strict/proof.md` line 39 (Harris lower half).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Harris's lower bound for the planar bond threshold. -/
theorem half_le_bondCriticalProb :
    (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 :=
  AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb.half_le_bondCriticalProb
end AhlbergHoffman.Strict
