import Mathlib

open MeasureTheory
open scoped Classical

namespace Prove2MeErdosReveszCubeCentres

abbrev Steps (d : ℕ) := ℕ → Fin d × Bool
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Independent uniform choices of an axis and a sign. -/
noncomputable def walkLaw (d : ℕ) (hd : 3 ≤ d) : Measure (Steps d) :=
  letI : Nonempty (Fin d × Bool) :=
    ⟨(⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 2) hd⟩, false)⟩
  Measure.infinitePi (X := fun _ : ℕ => Fin d × Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)

variable {d : ℕ}

/-- The empty sum starts at zero. Step k goes from time k to time k + 1. -/
def position (ω : Steps d) (n : ℕ) : Site d :=
  fun i => ∑ k ∈ Finset.range n,
    if (ω k).1 = i then (if (ω k).2 = true then (1 : ℤ) else -1) else 0

/-- Distinct sites visited at times 1 through n, with no automatic visit at time zero. -/
noncomputable def visited (ω : Steps d) (n : ℕ) : Finset (Site d) :=
  (Finset.Icc 1 n).image (position ω)

/-- The product of the closed integer intervals from z i - r to z i + r. -/
noncomputable def cube (z : Site d) (r : ℕ) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d → Fin (2 * r + 1))).image fun a i =>
    z i + ((a i).val : ℤ) - (r : ℤ)

/-- Every covered cube contains its centre, so the visited sites exhaust the candidates. -/
noncomputable def centresAt (ω : Steps d) (n r : ℕ) : Finset (Site d) :=
  (visited ω n).filter fun z => cube z r ⊆ visited ω n

/-- In positive dimension a covered cube has at least 2r + 1 distinct sites. -/
noncomputable def maxRadius (ω : Steps d) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun r => (centresAt ω n r).Nonempty).sup id

noncomputable def maxCentres (ω : Steps d) (n : ℕ) : Finset (Site d) :=
  centresAt ω n (maxRadius ω n)

/-- Time n is the first positive time the maximum radius reaches or exceeds r. -/
def IsFirstRadius (ω : Steps d) (r n : ℕ) : Prop :=
  1 ≤ n ∧ r ≤ maxRadius ω n ∧ ∀ k ∈ Finset.Ico 1 n, maxRadius ω k < r

noncomputable def asVector (z : Site d) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

noncomputable def scaledCentre (n : ℕ) (z : Site d) : Space d :=
  (Real.sqrt (n : ℝ))⁻¹ • asVector z

/-- First positive visit through n to any site of the cube, zero if there is none. -/
noncomputable def entryTime (ω : Steps d) (n : ℕ) (z : Site d) : ℕ :=
  let hits := (Finset.Icc 1 n).filter fun k => position ω k ∈ cube z (maxRadius ω n)
  if h : hits.Nonempty then hits.min' h else 0

/-- Conditional test expectation for a uniform choice among distinct maximizing centres. -/
noncomputable def tieAverage (n : ℕ) (f : ℝ × Space d → ℝ) (ω : Steps d) : ℝ :=
  let C := maxCentres ω n
  (∑ z ∈ C, f ((entryTime ω n z : ℝ) / (n : ℝ), scaledCentre n z)) / (C.card : ℝ)

/-- An independent uniform time and standard Gaussian vector, before scaling the vector. -/
noncomputable def uniformGaussian (d : ℕ) : Measure (ℝ × Space d) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (ProbabilityTheory.stdGaussian (Space d))

end Prove2MeErdosReveszCubeCentres
