import Mathlib

namespace Prove2MeDvoretzkyErdosSeries

open Filter Topology

/-- Independent fair bits on the countable product of discrete two-point spaces. -/
noncomputable def fairBits : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (X := fun _ : ℕ => Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- Index k denotes term n = k + 1. Include that term in the sum of squares. -/
noncomputable def prefixEnergy (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), b j ^ 2

/-- For nonnegative moduli tending to zero, test the logarithmic bound along nonzero terms. -/
def sublogEnergy (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → b k ≠ 0 →
    prefixEnergy b k ≤ ε * Real.log (1 / b k)

/-- Add 1 / (n log(n+1)) to the squared lower bound at term n = k + 1. -/
noncomputable def majorant (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (c k ^ 2 + 1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)))

def positivePowers (k : ℕ) : ℤ := (k : ℤ) + 1

/-- Every target has a full-dimensional fiber in every open ball centered on the unit
circle, using the limit of all initial sums in the given order. -/
def fullFibers (a : ℕ → ℂ) (freq : ℕ → ℤ) (ω : ℕ → Bool) : Prop :=
  ∀ w z : ℂ, ‖z‖ = 1 → ∀ r : ℝ, 0 < r →
    dimH {u : ℂ | ‖u‖ = 1 ∧ dist u z < r ∧
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        (if ω k = true then (1 : ℂ) else -1) * a k * u ^ (freq k)) atTop (𝓝 w)} = 1

end Prove2MeDvoretzkyErdosSeries
