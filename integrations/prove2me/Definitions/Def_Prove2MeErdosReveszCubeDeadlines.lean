import Mathlib

open MeasureTheory
open scoped Classical

namespace Prove2MeErdosReveszCubeDeadlines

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

noncomputable def asVector (z : Site d) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

open Filter
open scoped Topology

/-- Coverage of the fixed cube starting at y, with the indicated times allowed as visits. -/
noncomputable def coverProb (μ : Measure (Steps d)) (r : ℕ) (allowed : ℕ → Prop)
    (y : Site d) : ℝ :=
  (μ {ω | ∀ x ∈ cube (0 : Site d) r, ∃ j : ℕ, allowed j ∧ y + position ω j = x}).toReal

noncomputable def costScale (d r : ℕ) : ℝ :=
  (r : ℝ) ^ (d - 2) * Real.log (r : ℝ)

noncomputable def timeScale (d : ℕ) (u : ℝ) : ℝ :=
  u ^ d * Real.log u

/-- Lower bound at the origin and upper bound uniform over all starting sites. -/
def HasLogCost (p : ℕ → Site d → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
    Real.exp (-(c + ε) * costScale d r) < p r 0 ∧
    ∀ y : Site d, p r y < Real.exp (-(c - ε) * costScale d r)

/-- Continuum energies on compactly supported C¹ functions equal to one on the closed cube. -/
noncomputable def cubeEnergies (d : ℕ) (s : ℝ) : Set ℝ :=
  {e | ∃ f : Space d → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    (∀ x : Space d, (∀ i : Fin d, |x i| ≤ 1) → f x = 1) ∧
    e = ∫ x : Space d, (‖fderiv ℝ f x‖ ^ 2 / (2 * (d : ℝ)) + s * (f x) ^ 2)}

noncomputable def dualValues (A : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  (fun s : ℝ => A s - s * α) '' Set.Ici 0

noncomputable def secantSlopes (A : ℝ → ℝ) : Set ℝ :=
  (fun s : ℝ => (A s - A 0) / s) '' Set.Ioi 0

noncomputable def radiusScale (d : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (((d : ℝ) - 2) * Real.log (n : ℝ) / (a * Real.log (Real.log (n : ℝ))))
    (1 / ((d : ℝ) - 2))

/-- A window uses both endpoints, starts no earlier than time one and spans at most w steps. -/
noncomputable def windowCentres (ω : Steps d) (n w r : ℕ) : Finset (Site d) :=
  (visited ω n).filter fun z => ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ j - i ≤ w ∧
    cube z r ⊆ (Finset.Icc i j).image (position ω)

noncomputable def windowRadius (ω : Steps d) (n w : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun r => (windowCentres ω n w r).Nonempty).sup id

noncomputable def maxCentres (ω : Steps d) (n w : ℕ) : Finset (Site d) :=
  windowCentres ω n w (windowRadius ω n w)

def WindowLimit (ω : Steps d) (b : ℕ → ℝ) (w : ℕ → ℕ) (u : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (windowRadius ω n (w n) : ℝ) / b n) atTop (𝓝 u) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z ∈ maxCentres ω n (w n),
    |Real.log (1 + ‖asVector z‖) / Real.log (n : ℝ) - 1 / 2| < ε

end Prove2MeErdosReveszCubeDeadlines
