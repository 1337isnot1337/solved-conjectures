/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/IsShapeNorm.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm

/-!
# The shape-theorem norm.

Frozen statement-surface definition. Source: AH-tex 443-460 (pins in `sources/SOURCES.md`).
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- `μ` is the norm of the limit shape: almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`. -/
def IsShapeNorm (P : Measure Config) (μ : PlaneNorm) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
    cofinite (𝓝 0)

end AhlbergHoffman
