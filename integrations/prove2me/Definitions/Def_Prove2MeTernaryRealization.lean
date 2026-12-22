import Mathlib

namespace Prove2MeTernaryRealization

abbrev Vec (n : ℕ) := Fin n → ZMod 3

def realizable {n : ℕ} (A : Set (Vec n)) : Prop :=
  ∃ k : ℕ, ∃ u : Fin (2*k+3) → Vec n, ∃ q : Fin (2*k+3) → Vec k,
    ∀ S : Finset (Fin (2*k+3)), S.Nonempty →
      (∑ i ∈ S, q i) = 0 → (∑ i ∈ S, u i) ∈ A

def separableByQuadratic {n : ℕ} (A : Set (Vec n)) : Prop :=
  ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 2 ∧
    MvPolynomial.eval (0 : Vec n) p = 1 ∧ ∀ a ∈ A, MvPolynomial.eval a p = 0

end Prove2MeTernaryRealization
