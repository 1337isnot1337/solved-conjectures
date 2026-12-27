import Mathlib

namespace Prove2MeErdosReveszLocalTimeHistogram

/-- Independent fair bits on the countable product of discrete two-point spaces. -/
noncomputable def fairBits : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (X := fun _ : ℕ => Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- Bit i gives the step from time i to time i + 1. The empty sum starts the walk at 0. -/
def position (ω : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if ω i = true then (1 : ℤ) else -1

/-- Visits to x at times 1 through n inclusive. -/
def localTime (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => position ω k = x).card

/-- Largest number of distinct sites with a common positive local time. -/
def maxMultiplicity (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  let sites := (Finset.Icc 1 n).image (position ω)
  (Finset.Icc 1 n).sup fun r => (sites.filter fun x => localTime ω n x = r).card

/-- The normalized maximum, used only for n ≥ 3. -/
noncomputable def scaledMaximum (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (maxMultiplicity ω n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

end Prove2MeErdosReveszLocalTimeHistogram
