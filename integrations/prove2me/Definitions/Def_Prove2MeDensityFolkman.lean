import Mathlib

open scoped Classical

namespace Prove2MeDensityFolkman

def clique {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

end Prove2MeDensityFolkman
