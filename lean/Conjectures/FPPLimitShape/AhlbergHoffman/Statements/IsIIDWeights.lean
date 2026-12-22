/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/IsIIDWeights.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Probability.HasLaw
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Config

/-!
# Independent identically distributed weights.

Frozen statement-surface definition. Source: AH-tex 372-385 (pins in `sources/SOURCES.md`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- The weights are independent with common law `F`. -/
def IsIIDWeights (P : Measure Config) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge) (ω : Config) => ω e) P ∧ ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P

end AhlbergHoffman
