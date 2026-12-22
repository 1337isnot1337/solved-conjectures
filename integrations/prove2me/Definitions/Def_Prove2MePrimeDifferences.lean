import Mathlib

open scoped Classical

namespace Prove2MePrimeDifferences

noncomputable def differenceCount (p : ℕ) : ℕ :=
  Set.ncard {D : Set (ZMod p) | ∃ A : Set (ZMod p),
    D = {x | ∃ a ∈ A, ∃ b ∈ A, x = a - b}}

end Prove2MePrimeDifferences
