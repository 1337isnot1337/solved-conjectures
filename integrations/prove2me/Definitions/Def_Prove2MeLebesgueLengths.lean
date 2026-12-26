import Mathlib

namespace Prove2MeLebesgueLengths

/-- Exactly n distinct nodes in the closed interval, in any order. -/
def IsRow {n : ℕ} (X : Fin n → ℝ) : Prop :=
  Function.Injective X ∧ ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1

/-- Sum of absolute values of the degree at most n - 1 cardinal polynomials. -/
noncomputable def lebesgueFunction {n : ℕ} (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, |∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j)|

/-- Ordinary Lebesgue length of the strict superlevel set at height u. -/
noncomputable def superlevelLength {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : ℝ :=
  (MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ u < lebesgueFunction X x}).toReal

/-- For |a| < 1, one solution of Tₙ(x) = a in each open angular cell.
At a = 0 these are the first-kind Chebyshev roots. -/
noncomputable def levelRow (n : ℕ) (a : ℝ) (i : Fin n) : ℝ :=
  Real.cos (((i.val : ℝ) * Real.pi + Real.arccos ((-1 : ℝ) ^ i.val * a)) / (n : ℝ))

end Prove2MeLebesgueLengths
