/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/Grid.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The nearest-neighbour graph of `ℤ²`.

Frozen statement-surface definition. Source: AH-tex 246-250 (pins in `sources/SOURCES.md`).
-/

namespace AhlbergHoffman

/-- The nearest-neighbour graph of `ℤ²`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

end AhlbergHoffman
