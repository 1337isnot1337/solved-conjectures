import Mathlib

open Filter MeasureTheory
open scoped Classical Topology

namespace Prove2MeErdosReveszPlanarFreshCounts

abbrev Steps := ℕ → Fin 2 × Bool
abbrev Site := Fin 2 → ℤ

/-- Independent uniform choices of an axis and a sign. -/
noncomputable def walkLaw : Measure Steps :=
  Measure.infinitePi (X := fun _ : ℕ => Fin 2 × Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype (Fin 2 × Bool)).toMeasure)

/-- The empty sum starts at zero. Step k goes from time k to time k + 1. -/
def position (ω : Steps) (n : ℕ) : Site :=
  fun i => ∑ k ∈ Finset.range n,
    if (ω k).1 = i then (if (ω k).2 = true then (1 : ℤ) else -1) else 0

/-- Count distinct sites of the next m steps absent from the entire past through n. -/
noncomputable def freshCount (n m : ℕ) (ω : Steps) : ℕ :=
  (((Finset.Ioc n (n + m)).image (position ω)) \
    ((Finset.Icc 0 n).image (position ω))).card

/-- The window range includes the site at time n. -/
noncomputable def windowRange (n m : ℕ) (ω : Steps) : ℕ :=
  ((Finset.Icc n (n + m)).image (position ω)).card

/-- Visits to the endpoint, including time n and also time zero if applicable. -/
noncomputable def endpointVisits (n : ℕ) (ω : Steps) : ℕ :=
  ((Finset.Icc 0 n).filter fun i => position ω i = position ω n).card

noncomputable def logLength (n : ℕ) : ℝ := Real.log (n : ℝ)

noncomputable def criticalLength (n : ℕ) (u : ℝ) : ℕ :=
  ⌊Real.exp (u * Real.sqrt (logLength n))⌋₊

noncomputable def logCount (n m : ℕ) (ω : Steps) : ℝ :=
  Real.log (1 + (freshCount n m ω : ℝ))

noncomputable def walkProb (A : Set Steps) : ℝ := (walkLaw A).toReal

def VanishesInProbability (X : ℕ → Steps → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k => walkProb {ω | ε < |X k ω|}) atTop (𝓝 0)

/-- Expectation of f(E, √(2E) Z) for independent unit exponential E and standard normal Z. -/
noncomputable def mixedNormalMean (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) *
    (∫ z : ℝ, f (x, Real.sqrt (2 * x) * z) *
      (Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)))

end Prove2MeErdosReveszPlanarFreshCounts
