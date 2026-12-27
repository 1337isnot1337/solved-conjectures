import Mathlib

open MeasureTheory

namespace Prove2MeErdosReveszLongestHeadRuns

abbrev Draw := ℕ → unitInterval

noncomputable def drawLaw : Measure Draw :=
  Measure.infinitePi (X := fun _ : ℕ => unitInterval)
    (fun _ : ℕ => (volume : Measure unitInterval))

/-- Toss i + 1 is a head when coordinate i is below 1/2.
Subtract the last tail date (zero if absent) from the prefix length. -/
noncomputable def headSuffix (ω : Draw) (j : ℕ) : ℕ :=
  j - ((Finset.range j).filter fun i => (1 : ℝ) / 2 ≤ (ω i : ℝ)).sup (fun i => i + 1)

/-- Each positive longest run contributes one endpoint, possibly n itself. -/
noncomputable def longestMultiplicity (ω : Draw) (n : ℕ) : ℕ :=
  let dates := Finset.Icc 1 n
  let longest := dates.sup (headSuffix ω)
  (dates.filter fun j => 0 < longest ∧ headSuffix ω j = longest).card

/-- Last earlier positive date with threshold at most the current one, or zero. -/
def previousDate (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun m => k m ≤ k n).sup id

noncomputable def phi (y : ℝ) : ℝ :=
  y - 1 - Real.log y

noncomputable def latticePenalty (n r : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ h : ℕ, 1 ≤ h ∧
    z = phi ((n : ℝ) / ((2 : ℝ) ^ (h + 1) * (r : ℝ)))}

noncomputable def seriesTerm (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  let r := k n
  let gap := (n : ℝ) - (previousDate k n : ℝ)
  let w := min (1 : ℝ) ((r : ℝ) * gap / (n : ℝ))
  w * (1 / 2 : ℝ) ^ r / Real.sqrt (r : ℝ) * Real.exp (-(r : ℝ) * latticePenalty n r)

end Prove2MeErdosReveszLongestHeadRuns
