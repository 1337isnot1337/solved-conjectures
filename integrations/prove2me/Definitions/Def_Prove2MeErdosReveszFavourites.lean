import Mathlib

namespace Prove2MeErdosReveszFavourites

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

/-- All maximizers, including ties. Every unvisited site has local time zero. -/
def favourites (ω : ℕ → Bool) (n : ℕ) : Finset ℤ :=
  let sites := (Finset.range (n + 1)).image (position ω)
  sites.filter fun x => localTime ω n x = sites.sup (localTime ω n)

/-- Number of distinct sites that were favourites at least once through time n. -/
def distinctCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).biUnion (favourites ω)).card

end Prove2MeErdosReveszFavourites
