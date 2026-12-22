/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Infra/FPP/MeanBasic.lean. Changed here: the module keywords and import
  paths. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.FPP.MeanDefs
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The mean passage time

Basic properties of `h(x) = E T(0, x)` (`meanTime`) under a translation-invariant law:
- `E T(u, v) = h(v - u)`;
- `h(0) = 0` and `h ≥ 0`;
- subadditivity, `h(-x) = h(x)` and `h(n x) ≤ n h(x)`.

Two consequences of the time-constant property `T(0, n x)/n → μ(x)` almost surely
(`IsTimeConstant`):
- **`E T ≥ μ`** (the left inequality of [ADH, Thm 3.33]), by Fatou's lemma and
  `h(n x) ≤ n h(x)` (`le_meanTime`);
- the convergence in probability used in Alexander's argument (`tendsto_measure_lt_passageTime`).

The translation invariance of the law of independent weights is
`IsIIDWeights.measurePreserving_translate` (`CurvatureVariance.Infra.FPP.Model`), and
`passageTime_self` is in `CurvatureVariance.Infra.FPP.Walks`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace CurvatureVariance.Infra.FPP

variable {m : ℕ} {P : Measure (Config m)}

@[simp] theorem meanTime_zero : meanTime P 0 = 0 := by
  simp [meanTime]

theorem meanTime_nonneg (x : Vertex m) : 0 ≤ meanTime P x :=
  integral_nonneg fun _ => NNReal.coe_nonneg _

section Invariant

variable (hT : ∀ a : Vertex m, MeasurePreserving (translate a) P P)
include hT

/-- `E T(u, v) = h(v - u)` under a translation-invariant law. -/
theorem integral_passageTime_eq_meanTime (u v : Vertex m) :
    ∫ ω, (passageTime ω u v : ℝ) ∂P = meanTime P (v - u) := by
  have := integral_passageTime_add (hT u) 0 (v - u)
  simp only [zero_add, sub_add_cancel] at this
  exact this

/-- `h(-x) = h(x)`. -/
theorem meanTime_neg (x : Vertex m) : meanTime P (-x) = meanTime P x := by
  have h1 : meanTime P (-x) = ∫ ω, (passageTime ω (-x) 0 : ℝ) ∂P := by
    unfold meanTime
    congr 1
    funext ω
    rw [passageTime_symm]
  rw [h1, integral_passageTime_eq_meanTime hT, zero_sub, neg_neg]

variable (hI : ∀ u v : Vertex m, Integrable (fun ω => (passageTime ω u v : ℝ)) P)
include hI

/-- **Subadditivity** of the mean passage time. -/
theorem meanTime_add_le (x y : Vertex m) : meanTime P (x + y) ≤ meanTime P x + meanTime P y := by
  have hpt : ∀ ω : Config m, (passageTime ω 0 (x + y) : ℝ) ≤
      passageTime ω 0 x + passageTime ω x (x + y) := fun ω => by
    exact_mod_cast passageTime_triangle ω 0 x (x + y)
  calc meanTime P (x + y) ≤ ∫ ω, ((passageTime ω 0 x : ℝ) + passageTime ω x (x + y)) ∂P :=
        integral_mono (hI 0 (x + y)) ((hI 0 x).add (hI x (x + y))) hpt
    _ = meanTime P x + meanTime P y := by
        rw [integral_add (hI 0 x) (hI x (x + y)), integral_passageTime_eq_meanTime hT x (x + y),
          add_sub_cancel_left]
        rfl

end Invariant

end CurvatureVariance.Infra.FPP
