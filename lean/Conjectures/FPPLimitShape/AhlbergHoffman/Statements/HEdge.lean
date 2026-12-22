/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/HEdge.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Edge

/-!
# Horizontal edges.

Frozen statement-surface definition. Source: AH-tex 372-385 (pins in `sources/SOURCES.md`).
-/

namespace AhlbergHoffman

/-- The edge `{x, x + (1,0)}`. -/
def hEdge (x : ℤ × ℤ) : Edge := ⟨s(x, x + (1, 0)), by simp [grid]⟩

end AhlbergHoffman
