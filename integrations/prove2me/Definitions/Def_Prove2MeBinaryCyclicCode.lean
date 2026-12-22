import Mathlib

namespace Prove2MeBinaryCyclicCode

open scoped Classical

variable {E : Type} [Field E] [Fintype E]

noncomputable def scale (t : E) (U : Finset E) : Finset E :=
  U.image (fun x => t * x)

noncomputable def spread (k : ℕ) (E : Type) [Field E] [Fintype E] :
    Finset (Finset E) :=
  (Finset.univ.erase (0 : E)).image fun t =>
    scale t (Finset.univ.filter fun x : E => x ^ (2 ^ k : ℕ) = x)

def cyclicCode (k : ℕ) (C : Finset (Finset E)) : Prop :=
  C.Nonempty ∧ (∀ U ∈ C, U.card = 2 ^ k ∧ 0 ∈ U ∧
    (∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) ∧ ∀ t : E, t ≠ 0 → scale t U ∈ C) ∧
  ∀ U ∈ C, ∀ V ∈ C, U ≠ V → (U ∩ V).card ≤ 2

end Prove2MeBinaryCyclicCode
