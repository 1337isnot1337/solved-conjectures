/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/AssumptionA1.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.HEdge
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.VEdge

/-!
# Assumption A1.

Frozen statement-surface definition. Source: AH-tex 372-385 (pins in `sources/SOURCES.md`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- **Assumption A1**: `P` is a product measure whose common marginal is continuous (atomless), and
the minimum of the weights of the four edges incident to the origin has a finite second moment. -/
def AssumptionA1 (P : Measure Config) : Prop :=
  ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ IsIIDWeights P F ∧ (∀ x : ℝ≥0, F {x} = 0) ∧
    ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0))) (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1))))
      : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞

end AhlbergHoffman
