import Mathlib

namespace Prove2MeErdosStretchedExponentialFrequencies

open MeasureTheory

/-- Cosine sum over indices 1 through N, with phases in radians. -/
noncomputable def normalizedSum (m : ℕ → ℤ) (θ : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) *
    ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (m k : ℝ) * x + θ k)

/-- Distribution function of the centered Gaussian of variance one. -/
noncomputable def standardNormalCDF (t : ℝ) : ℝ :=
  (∫ y in Set.Iic t, Real.exp (-(y ^ 2) / 2)) / Real.sqrt (2 * Real.pi)

end Prove2MeErdosStretchedExponentialFrequencies
