import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeRectangleMajor

abbrev Diagram := Finset (ℕ × ℕ)
abbrev Filling (s : Diagram) := Fin s.card ≃ ↥s

noncomputable def tabs (s : Diagram) : Finset (Filling s) :=
  Finset.univ.filter fun f => ∀ i j, (f i).val ≤ (f j).val → i ≤ j

def major {s : Diagram} (f : Filling s) : ℕ :=
  ∑ i : Fin s.card, ∑ j : Fin s.card,
    if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0

noncomputable def coeff (s : Diagram) (k : ℕ) : ℕ :=
  ((tabs s).filter fun f => major f = k).card

noncomputable def shifted (a b j : ℕ) : ℕ :=
  coeff (Finset.range a ×ˢ Finset.range b) (b * a.choose 2 + j)

end Prove2MeRectangleMajor
