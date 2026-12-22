/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/Plane.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plane.

Frozen statement-surface definition. Source: AH-tex 251, 332-334 (pins in `sources/SOURCES.md`).
-/

namespace AhlbergHoffman

/-- The plane `ℝ²` with the Euclidean norm. -/
@[reducible] def Plane : Type := EuclideanSpace ℝ (Fin 2)

end AhlbergHoffman
