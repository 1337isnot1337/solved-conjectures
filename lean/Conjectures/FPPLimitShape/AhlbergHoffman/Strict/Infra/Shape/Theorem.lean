/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Strict/Infra/Shape/Theorem.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Theorem
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm

/-!
# The uniform shape theorem for a subcritical zero atom

The row and column estimates (`exists_rate`, `ColGood`), their ergodic density,
and the local-cost bounds already hold without atomlessness. Apply the
subcritical norm construction and the existing deterministic uniformity proof.
The conclusion holds on one full-measure event over all lattice targets.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open AhlbergHoffman.Shape

namespace AhlbergHoffman.Strict.Shape

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- The shape theorem with atoms and ties allowed: only the zero atom must be subcritical. -/
theorem exists_isShapeNorm_of_iid [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  AhlbergHoffman.Shape.exists_isShapeNorm_of_subcritical hP h0 hA

end AhlbergHoffman.Strict.Shape
