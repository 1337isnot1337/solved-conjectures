import Mathlib

open Filter
open scoped Topology

namespace Prove2MeSignedBlocks

def signedSet (r s : ℕ) (A : Finset ℤ) : Set ℤ :=
  {z | ∃ (f : Fin r → ℤ) (g : Fin s → ℤ),
    (∀ i, f i ∈ A) ∧ (∀ j, g j ∈ A) ∧ (∑ i, f i) - (∑ j, g j) = z}

def starts (S : Set ℤ) (d : ℤ) : Set ℤ := {x | x ∈ S ∧ x - d ∉ S}

end Prove2MeSignedBlocks
