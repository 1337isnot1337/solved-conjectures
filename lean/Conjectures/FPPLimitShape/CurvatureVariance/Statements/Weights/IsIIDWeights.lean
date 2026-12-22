/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Statements/Weights/IsIIDWeights.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.Probability.HasLaw
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge

/-!
# `CurvatureVariance.IsIIDWeights`

One of the definitions in which the statements of this library are written: the main theorem
`CurvatureVariance.lintegral_exp_passageTime_le` (Theorem `thm:main`), its corollary
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`, the theorem at one direction
`CurvatureVariance.evariance_passageTime_floorVertex_le`, the results the paper cites and their
companions. Each statement and each definition is in a file of its own, and depends only on Mathlib
and on these definitions.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The weights are independent and identically distributed with law `F` (the introduction): under
the law `P` of the configuration, the weights `ω e` of the nearest-neighbour edges are independent,
each with law `F`. The predicate determines `P` (`IsIIDWeights.unique`) and is satisfiable
(`exists_isIIDWeights`). -/
def IsIIDWeights {m : ℕ} (P : Measure (Config m)) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge m) (ω : Config m) => ω e) P ∧
    ∀ e : Edge m, HasLaw (fun ω : Config m => ω e) F P

end CurvatureVariance
