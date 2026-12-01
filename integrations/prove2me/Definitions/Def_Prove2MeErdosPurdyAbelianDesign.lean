import Mathlib

namespace Prove2MeErdosPurdyAbelianDesign

def Design {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V)) : Prop :=
  (∀ T ∈ B, 2 ≤ T.card ∧ T.card < Fintype.card V) ∧
  ∀ u v : V, u ≠ v → ∃! T : Finset V, T ∈ B ∧ u ∈ T ∧ v ∈ T

end Prove2MeErdosPurdyAbelianDesign
