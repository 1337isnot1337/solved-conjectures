/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Statements/ToPlane.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Combinatorics.SimpleGraph.Init
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.Plane

/-!
# Lattice points in the plane.

Frozen statement-surface definition. Source: AH-tex 251 (pins in `sources/SOURCES.md`).
-/

open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

end AhlbergHoffman
