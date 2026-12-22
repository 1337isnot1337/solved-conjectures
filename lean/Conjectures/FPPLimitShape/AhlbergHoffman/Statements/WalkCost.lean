/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/WalkCost.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Config

/-!
# The cost of a walk.

Frozen statement-surface definition. Source: AH-tex 246-250 (pins in `sources/SOURCES.md`).
-/

open scoped NNReal

namespace AhlbergHoffman

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

end AhlbergHoffman
