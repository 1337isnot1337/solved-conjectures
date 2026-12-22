/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Providers/MeasureReachableSphereLe.lean. Changed here: the module keywords and import paths.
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
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Inputs.SupNorm
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Percolation.OpenGraph
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.Percolation.LatticeSharpness

/-!
# Provider of `CurvatureVariance.measure_reachable_sphere_le`

Proves `CurvatureVariance.Providers.measure_reachable_sphere_le` with exactly the type of the
statement `CurvatureVariance.Statements.Inputs.MeasureReachableSphereLe`, from
`Infra.Percolation.measure_reachable_sphere_le` (stated with `latticeSupNorm`, whose body is that of
the definition `supNorm`: the two agree definitionally). The statement is proved by `by exact` of
this theorem applied to its binders.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance.Providers

/-- **[Duminil-Copin and Tassion, Theorem 1.1(1)]** (the decay below `p_c` behind Kesten's estimate
under `F(0) < p_c`): for bond percolation on `ℤ^d`, `d ≥ 2`, and
`p < p_c`, there is `c = c(p) > 0` such that `P_p[0 ↔ ∂Λ_n] ≤ e^{−cn}` for every `n ≥ 1`. -/
theorem measure_reachable_sphere_le {m : ℕ} (hm : 1 ≤ m) (p : unitInterval)
    (hp : (p : ℝ) < bondCriticalProb m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      setBernoulli (Set.univ : Set (Edge m)) p
          {S | ∃ x : Vertex m, supNorm x = n ∧ (openGraph m S).Reachable 0 x} ≤
        ENNReal.ofReal (Real.exp (-(c * n))) :=
  Infra.Percolation.measure_reachable_sphere_le hm p hp

end CurvatureVariance.Providers
