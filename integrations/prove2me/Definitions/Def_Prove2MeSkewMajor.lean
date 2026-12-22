import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeSkewMajor

abbrev Diagram := Finset (ℕ × ℕ)
abbrev Filling (s : Diagram) := Fin s.card ≃ ↥s

noncomputable def tabs (s : Diagram) : Finset (Filling s) :=
  Finset.univ.filter fun f => ∀ i j, (f i).val ≤ (f j).val → i ≤ j

def major {s : Diagram} (f : Filling s) : ℕ :=
  ∑ i : Fin s.card, ∑ j : Fin s.card,
    if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0

def longest (s : Diagram) : ℕ :=
  s.sup fun p => max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card

noncomputable def avg (s : Diagram) : ℝ :=
  (∑ f ∈ tabs s, (major f : ℝ)) / (tabs s).card

noncomputable def sd (s : Diagram) : ℝ :=
  Real.sqrt ((∑ f ∈ tabs s, ((major f : ℝ) - avg s)^2) / (tabs s).card)

def skew (s : Diagram) : Prop :=
  ∀ p ∈ s, ∀ r ∈ s, ∀ q, p ≤ q → q ≤ r → q ∈ s

noncomputable def cdf (s : Diagram) (x : ℝ) : ℝ :=
  (((tabs s).filter fun f => ((major f : ℝ) - avg s) / sd s ≤ x).card : ℝ) /
    (tabs s).card

end Prove2MeSkewMajor
