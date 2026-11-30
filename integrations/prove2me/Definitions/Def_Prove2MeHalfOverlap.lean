import Mathlib

namespace Prove2MeHalfOverlap

abbrev Vertices := (Cardinal.aleph.{0} 2).out
abbrev Colors := (Cardinal.aleph.{0} 1).out

def Proper {V C : Type} (E : Set (Finset V)) (c : V → C) : Prop :=
  ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

end Prove2MeHalfOverlap
