import Mathlib

open MeasureTheory
open scoped Classical

namespace Prove2MeErdosReveszNewSite

abbrev Steps (d : ℕ) := ℕ → Fin d × Bool
abbrev Site (d : ℕ) := Fin d → ℤ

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

/-- From each time j ≥ a, count steps through the first visit outside the range at times a to j. -/
def IsWaitSequence (ω : Steps d) (a : ℕ) (W : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j →
    IsLeast {k : ℕ | 0 < k ∧ position ω (j + k) ∉ (Finset.Icc a j).image (position ω)} (W j)

/-- Only the starting times of the waits are bounded by n. -/
def runningMax (a : ℕ) (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.Icc a n).sup W

noncomputable def waitScale (d n : ℕ) : ℝ :=
  Real.rpow (Real.log (n : ℝ)) ((d : ℝ) / ((d : ℝ) - 2)) /
    Real.rpow (Real.log (Real.log (n : ℝ))) (2 / ((d : ℝ) - 2))

end Prove2MeErdosReveszNewSite
