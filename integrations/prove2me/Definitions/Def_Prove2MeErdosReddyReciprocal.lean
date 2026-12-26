import Mathlib

namespace Prove2MeErdosReddyReciprocal

open MeasureTheory

/-- The real value on the real axis under the real Taylor coefficient hypothesis. -/
noncomputable def rayValue (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  (f (x : ℂ)).re

/-- Infimum of uniform error bounds for reciprocals of real polynomials
of degree at most n with no zeros on the closed nonnegative ray. -/
noncomputable def bestError (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  sInf {E : ℝ | 0 ≤ E ∧ ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
    ∀ x : ℝ, 0 ≤ x → p.eval x ≠ 0 ∧ |1 / rayValue f x - 1 / p.eval x| ≤ E}

/-- Unnormalized Beta(ρ, 1/2) density, used only on (0, 1). -/
noncomputable def betaWeight (ρ t : ℝ) : ℝ :=
  t ^ (ρ - 1) / Real.sqrt (1 - t)

/-- The mass below u is half the total mass. Both endpoints are excluded. -/
def IsBetaMedian (ρ u : ℝ) : Prop :=
  u ∈ Set.Ioo (0 : ℝ) 1 ∧
  IntegrableOn (betaWeight ρ) (Set.Ioo (0 : ℝ) 1) ∧
  2 * (∫ t in Set.Ioo (0 : ℝ) u, betaWeight ρ t) =
    ∫ t in Set.Ioo (0 : ℝ) 1, betaWeight ρ t

/-- Limiting root expressed in terms of the median. -/
noncomputable def rootRate (u : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - u)) / (1 + Real.sqrt (1 - u))

end Prove2MeErdosReddyReciprocal
