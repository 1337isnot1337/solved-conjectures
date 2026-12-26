import Mathlib

namespace Prove2MeEGHStrongValency

abbrev Vertex := (Cardinal.aleph.{0} 1).out
abbrev RowIndex := (Cardinal.aleph.{0} 2).out

def TransversalHypothesis : Prop :=
  ∃ f : RowIndex → Vertex → ℕ,
    ∀ i j : RowIndex, i ≠ j → Set.Countable {x : Vertex | f i x = f j x}

def HasCountableStrongValency (H : Set (Set Vertex)) : Prop :=
  ∀ x : Vertex, ∀ S : Set (Set Vertex), S ⊆ H →
    (∀ E ∈ S, ∀ F ∈ S, E ≠ F → E ∩ F = {x}) → S.Countable

end Prove2MeEGHStrongValency
