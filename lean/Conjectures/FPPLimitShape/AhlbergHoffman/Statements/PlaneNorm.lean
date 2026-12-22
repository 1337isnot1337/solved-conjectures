/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/PlaneNorm.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Combinatorics.SimpleGraph.Init
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Plane

/-!
# Norms on the plane.

Frozen statement-surface definition. Source: AH-tex 332-334, 443-460 (pins in `sources/SOURCES.md`).
-/

open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- The norms on `ℝ²`. -/
@[reducible] def PlaneNorm : Type := {μ : Seminorm ℝ Plane // ∀ x, μ x = 0 → x = 0}

end AhlbergHoffman
