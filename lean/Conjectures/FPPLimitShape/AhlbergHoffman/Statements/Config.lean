/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/Config.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Basic.NNReal.Defs
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Edge

/-!
# Weight configurations.

Frozen statement-surface definition. Source: AH-tex 246 (pins in `sources/SOURCES.md`).
-/

open scoped NNReal

namespace AhlbergHoffman

/-- Weight configurations `ω ∈ Ω₁ = [0,∞)^{E²}`. -/
@[reducible] def Config : Type := Edge → ℝ≥0

end AhlbergHoffman
