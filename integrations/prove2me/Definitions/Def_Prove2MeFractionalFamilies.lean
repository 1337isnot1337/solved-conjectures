import Mathlib

namespace Prove2MeFractionalFamilies

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Sizes {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card = B.card → A = B

def ClosedTo {n : ℕ} (θ : ℚ) (r : ℕ) (F : Family n) : Prop :=
  ∀ G : Family n, G ⊆ F → 2 ≤ G.card → G.card ≤ r →
    ∃ A ∈ G, (((Finset.univ.filter fun x : Fin n => ∀ B ∈ G, x ∈ B).card : ℕ) : ℚ) =
      θ * A.card

end Prove2MeFractionalFamilies
