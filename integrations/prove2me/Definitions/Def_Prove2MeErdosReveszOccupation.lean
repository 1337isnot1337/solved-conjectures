import Mathlib

namespace Prove2MeErdosReveszOccupation

/-- Independent fair bits on the countable product of discrete two-point spaces. -/
noncomputable def fairBits : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (X := fun _ : ℕ => Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- Bit i gives the step from time i to time i + 1. The empty sum starts the walk at 0. -/
def position (ω : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if ω i = true then (1 : ℤ) else -1

/-- Visits to x at times 0 through n inclusive. -/
def localTime (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => position ω k = x).card

/-- Number of distinct visited sites with exactly r visits, used for positive r. -/
def siteCount (ω : ℕ → Bool) (n r : ℕ) : ℕ :=
  let sites := (Finset.range (n + 1)).image (position ω)
  (sites.filter fun x => localTime ω n x = r).card

/-- Number of undirected edges crossed exactly once in the first n steps.
Each edge is identified by its smaller endpoint. -/
def onceCrossedEdges (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  let edge := fun i : ℕ => min (position ω i) (position ω (i + 1))
  let steps := Finset.range n
  ((steps.image edge).filter fun x => (steps.filter fun i => edge i = x).card = 1).card

/-- The site statistic divided by the square of the natural logarithm, used on tails. -/
noncomputable def scaledSiteCount (ω : ℕ → Bool) (n r : ℕ) : ℝ :=
  (siteCount ω n r : ℝ) / (Real.log (n : ℝ)) ^ 2

/-- Eventually nondecreasing and comparable with log log t on a real half-line. -/
def boundaryProfile (g : ℝ → ℝ) : Prop :=
  ∃ a b T : ℝ, 0 < a ∧ 0 < b ∧ 3 ≤ T ∧ MonotoneOn g (Set.Ici T) ∧
    ∀ t : ℝ, T ≤ t →
      a * Real.log (Real.log t) ≤ g t ∧ g t ≤ b * Real.log (Real.log t)

/-- Finiteness at infinity of the integral with weight g^(3/2) exp(-g/2) dt/t. -/
def finiteTailIntegral (g : ℝ → ℝ) : Prop :=
  ∃ T : ℝ, 3 ≤ T ∧ MeasureTheory.IntegrableOn
    (fun t : ℝ => g t * Real.sqrt (g t) * Real.exp (-(g t) / 2) / t) (Set.Ici T)

end Prove2MeErdosReveszOccupation
