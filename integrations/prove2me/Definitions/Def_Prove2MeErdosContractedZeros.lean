import Mathlib

namespace Prove2MeErdosContractedZeros

open Filter MeasureTheory
open scoped Classical Topology

def IsWeight (w : ℝ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x : ℝ, 0 < w x ∧ w x < C) ∧
  ∀ m : ℕ, Integrable (fun x : ℝ => |x| ^ m * w x)

def IsMonicOrthogonal (w : ℝ → ℝ) (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n ∧
    ∀ m : ℕ, m < n → (∫ x : ℝ, (P n).eval x * x ^ m * w x) = 0

def HasErdosDecay (w : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, 0 < k →
    Tendsto (fun x : ℝ => w x / Real.exp (-(|x| ^ k)))
      (Filter.comap (fun x : ℝ => |x|) atTop) (𝓝 0)

noncomputable def leastZero (p : Polynomial ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ p.roots}

noncomputable def zeroSpan (p : Polynomial ℝ) : ℝ :=
  sSup {x : ℝ | x ∈ p.roots} - leastZero p

noncomputable def contractedAngle (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  Real.arccos (2 * (x - leastZero p) / zeroSpan p - 1)

noncomputable def arcFrequency (p : Polynomial ℝ) (a b : ℝ) : ℝ :=
  let count := (p.roots.filter fun x => contractedAngle p x ∈ Set.Ioo a b).card
  (count : ℝ) / (p.natDegree : ℝ)

def AngularLaw (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi →
    Tendsto (fun n => arcFrequency (P n) a b) atTop (𝓝 ((b - a) / Real.pi))

def SlowlyVaryingSpans (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun n : ℕ => zeroSpan (P ⌊c * (n : ℝ)⌋₊) / zeroSpan (P n)) atTop (𝓝 1)

noncomputable def levelWidth (w : ℝ → ℝ) (X s : ℝ) : ℝ :=
  sSup {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ w (-x)} +
  sSup {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ w x}

def SlowlyVaryingWidths (w : ℝ → ℝ) (X : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun s : ℝ => levelWidth w X (c * s) / levelWidth w X s) atTop (𝓝 1)

end Prove2MeErdosContractedZeros
