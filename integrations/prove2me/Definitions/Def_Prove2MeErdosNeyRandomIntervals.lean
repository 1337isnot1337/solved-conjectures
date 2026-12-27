import Mathlib

open Filter MeasureTheory

namespace Prove2MeErdosNeyRandomIntervals

abbrev Draw := ℕ × ℕ → unitInterval

/-- Row zero initializes the colors. Row t + 1 drives the step from t to t + 1. -/
noncomputable def drawLaw : Measure Draw :=
  Measure.infinitePi (X := fun _ : ℕ × ℕ => unitInterval)
    (fun _ : ℕ × ℕ => (volume : Measure unitInterval))

/-- True means white. Each site reads both old colors before any update takes effect. -/
noncomputable def white (p q : ℝ) (u : ℕ → ℝ) (ω : Draw) : ℕ → ℕ → Bool
  | 0, i => if (ω (0, i) : ℝ) < u i then true else false
  | t + 1, i =>
    let x := white p q u ω t i
    let y := white p q u ω t (i + 1)
    let z := (ω (t + 1, i) : ℝ)
    if z < q then y else if z < p then (x || y) else x

/-- Changes of the color of [0,1) in the first t updates. -/
noncomputable def changeCount (p q : ℝ) (u : ℕ → ℝ) (ω : Draw) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => white p q u ω (s + 1) 0 ≠ white p q u ω s 0).card

noncomputable def retention (p q : ℝ) : ℝ :=
  (p - q) / (p * (1 - q))

noncomputable def binomMass (r : ℝ) (n k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * r ^ k * (1 - r) ^ (n - k)

/-- The (i+1)st q-success strictly precedes the jth independent p-success.
The last q-success occurs at trial i+n+1, after exactly n failures. -/
noncomputable def race (p q : ℝ) (i j : ℕ) : ℝ :=
  ∑' n : ℕ, binomMass q (i + n) i * q *
    ∑ k ∈ Finset.range j, binomMass p (i + n + 1) k

noncomputable def gapWeight (p q : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  let b := fun k => retention p q * u k
  ∑' d : ℕ,
    let j := i + d + 1
    b i * b j * (∏ k ∈ Finset.Ioo i j, (1 - b k)) * race p q i j

noncomputable def gapSum (p q : ℝ) (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, gapWeight p q u i

noncomputable def critical (p q : ℝ) : ℝ :=
  1 / (retention p q * Real.log (p / q))

def HasLogLogProfile (u : ℕ → ℝ) (a c : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i : ℕ in atTop,
    |(i : ℝ) * u i - (a * Real.log (Real.log (i : ℝ)) +
      c * Real.log (Real.log (Real.log (i : ℝ))))| ≤ B

end Prove2MeErdosNeyRandomIntervals
