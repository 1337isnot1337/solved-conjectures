import Mathlib

namespace Prove2MeLipschitzClustering

abbrev FiniteCluster (E : Type*) (n : ℕ) := {A : Finset E // A.Nonempty ∧ A.card ≤ n}

end Prove2MeLipschitzClustering
