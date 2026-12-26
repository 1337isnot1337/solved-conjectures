import Mathlib

open MeasureTheory

namespace Prove2MeCsakiErdosReveszExcursionCoverage

abbrev Draw := ℕ → unitInterval

noncomputable def drawLaw : Measure Draw :=
  Measure.infinitePi (X := fun _ : ℕ => unitInterval)
    (fun _ : ℕ => (volume : Measure unitInterval))

noncomputable def walk (ω : Draw) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if (ω i : ℝ) < 1 / 2 then (1 : ℤ) else -1

/-- Include the horizon even if the walk has not yet returned to zero. -/
noncomputable def pieceEnds (ω : Draw) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun b => walk ω b = 0 ∨ b = n

noncomputable def pieceLength (ω : Draw) (b : ℕ) : ℕ :=
  b - ((Finset.range b).filter fun a => walk ω a = 0).sup id

/-- Maximize over at most k distinct endpoints so equal lengths retain multiplicity. -/
noncomputable def coveredLength (ω : Draw) (n k : ℕ) : ℕ :=
  ((pieceEnds ω n).powerset.filter fun s => s.card ≤ k).sup fun s =>
    ∑ b ∈ s, pieceLength ω b

noncomputable def lowerTransform (t : ℝ) : ℝ :=
  ∫ u : ℝ in Set.Ioo (0 : ℝ) 1, Real.exp (-t / u ^ 2)

noncomputable def tailTransform (s : ℝ) : ℝ :=
  ∫ v : ℝ in Set.Ioi (1 : ℝ), (Real.exp (s / v ^ 2) - 1)

noncomputable def rho (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ s : ℝ, 0 < s ∧ tailTransform s < 1 ∧
    r = lowerTransform (s * (x / (1 - x))) / (1 - tailTransform s)}

noncomputable def rankWeight (x : ℝ) (k : ℕ) : ℝ :=
  rho x ^ k / Real.sqrt (k : ℝ)

/-- One index per occupied pair of positive rank and logarithmic cell. -/
def occupiedCells (f : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ ∃ n : ℕ, 0 < n ∧ f n = p.1 ∧
    ⌊(p.1 : ℝ) * Real.log (n : ℝ)⌋₊ = p.2}

noncomputable def blockMinimum (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ n : ℕ, 0 < n ∧ ⌊Real.log (n : ℝ)⌋₊ = j ∧ f n = k}

end Prove2MeCsakiErdosReveszExcursionCoverage
