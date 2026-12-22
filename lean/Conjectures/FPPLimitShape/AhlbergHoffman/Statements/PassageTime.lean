/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/PassageTime.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.WalkCost

/-!
# The passage time.

Frozen statement-surface definition. Source: AH-tex 246-250 (pins in `sources/SOURCES.md`).
-/

open scoped NNReal

namespace AhlbergHoffman

/-- The passage time `T(u, v)`: the infimum of the costs of the walks from `u` to `v`. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ≥0 :=
  ⨅ p : grid.Walk u v, walkCost ω p

end AhlbergHoffman
