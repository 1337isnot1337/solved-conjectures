/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Infra/FPP/MeanDefs.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.FPP.Hypotheses
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean passage time

The expected time from the origin and the lattice embedding identity
used in the directional time-constant proof.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.FPP

variable {m : ℕ}

/-- The mean passage time `E T(0, x)`. -/
noncomputable def meanTime (P : Measure (Config m)) (x : Vertex m) : ℝ :=
  ∫ ω, (passageTime ω 0 x : ℝ) ∂P

/-- The point of a natural multiple of a vertex. -/
theorem point_nsmul (n : ℕ) (z : Vertex m) : point (n • z) = (n : ℝ) • point z := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, point_add, ih]; push_cast; rw [add_smul, one_smul]

end CurvatureVariance.Infra.FPP
