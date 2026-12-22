/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Infra/Geodesics/Basic.lean. Changed here: the module keywords, import paths
  and a few proof steps for the Mathlib version. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.Kesten.Estimate
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-!
# Geodesics exist almost surely

Under independent weights with law `F` (zero weights allowed), Kesten's estimate
[ADH, Proposition 4.4] — a self-avoiding path from the origin with at least `n` edges costs at
least `a n`, except on an event of probability at most `e^{-C₉ n}` — implies that almost surely
every passage time `T(u, v)` is attained by a self-avoiding path
(`ae_exists_isPath_walkCost_eq_passageTime_of_kesten`). Kesten's estimate enters as the
hypothesis `hK`, with exactly the conclusion of the statement
`measure_exists_isPath_walkCost_lt_le`.

* `walkCost_bypass_le`: loop erasure does not increase the cost (by
  `Kesten.walkCost_le_of_darts_sublist`).
* `mapWeights g`: the weights transported by a lattice automorphism; it preserves the product law
  (`measurePreserving_mapWeights`) and the costs of transported walks
  (`walkCost_map_mapWeights`), so the cheap-path event at `u` is no more likely than at the origin
  (`measure_exists_isPath_le_of_isIIDWeights`).
* `ae_eventually_le_walkCost_of_kesten`: Borel–Cantelli; almost surely, from every vertex,
  eventually in `n` every self-avoiding path with at least `n` edges costs at least `a n`.
* `exists_isPath_walkCost_eq_passageTime`: deterministically, under this conclusion the infimum
  defining `T(u, v)` is attained among the finitely many short self-avoiding paths.
* `ae_exists_isPath_walkCost_eq_passageTime`: **[ADH, Proposition 4.4]** in the combined form of
  its parts 1 and 2, from Kesten's estimate `Kesten.measure_exists_isPath_walkCost_lt_le`.
-/

open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.Geodesics

open CurvatureVariance.Infra.Percolation CurvatureVariance.Infra.Kesten

variable {m : ℕ}

/-! ### Costs of walks -/

/-- **Loop erasure does not increase cost** (zero weights allowed). -/
theorem walkCost_bypass_le [DecidableEq (Vertex m)] (ω : Config m) {u v : Vertex m}
    (p : (latticeGraph m).Walk u v) : walkCost ω p.bypass ≤ walkCost ω p :=
  Kesten.walkCost_le_of_darts_sublist ω _ _ p.darts_bypass_sublist_darts

/-- Changing the endpoint proofs of a walk does not change its cost. -/
@[simp] theorem walkCost_copy (ω : Config m) {u v u' v' : Vertex m}
    (p : (latticeGraph m).Walk u v) (hu : u = u') (hv : v = v') :
    walkCost ω (p.copy hu hv) = walkCost ω p := by
  subst hu hv
  rfl

/-! ### Transport of weights by automorphisms -/

/-- The weights transported by an automorphism `g` of the lattice: the edge `g e` carries the
weight of `e`. -/
def mapWeights (g : latticeGraph m ≃g latticeGraph m) (ω : Config m) : Config m :=
  fun e => ω (g.symm.mapEdgeSet e)

/-- Transport of weights is the reindexing of coordinates by the edge map of `g`. -/
theorem mapWeights_eq_piCongrLeft (g : latticeGraph m ≃g latticeGraph m) :
    (mapWeights g : Config m → Config m) =
      MeasurableEquiv.piCongrLeft (fun _ : Edge m => ℝ≥0) g.mapEdgeSet := by
  funext ω e
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp only [mapWeights, cast_eq]
  rfl

end CurvatureVariance.Infra.Geodesics
