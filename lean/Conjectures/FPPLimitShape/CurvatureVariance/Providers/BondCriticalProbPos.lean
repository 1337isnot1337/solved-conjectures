/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Providers/BondCriticalProbPos.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.Percolation.LatticeSharpness

/-!
# Provider of `CurvatureVariance.bondCriticalProb_pos`

Proves `CurvatureVariance.Providers.bondCriticalProb_pos` with exactly the type of the statement
`CurvatureVariance.Statements.Companions.BondCriticalProbPos`, from
`Infra.Percolation.bondCriticalProb_pos`. The statement is proved by `by exact` of this theorem
applied to its binders.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance.Providers

/-- The critical probability of bond percolation on `ℤ^d`, `d ≥ 2`, is positive, so (W) is
satisfiable (for example by the law `δ_1`). -/
theorem bondCriticalProb_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bondCriticalProb m :=
  Infra.Percolation.bondCriticalProb_pos hm

end CurvatureVariance.Providers
