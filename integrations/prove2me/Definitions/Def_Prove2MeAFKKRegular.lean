import Mathlib

open scoped Classical

namespace Prove2MeAFKKRegular

def indep {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

noncomputable def survives {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun W : Finset (Fin n) =>
    ∃ S : Finset (Fin n), S ⊆ W ∧ S.card = k ∧ indep G S).card

end Prove2MeAFKKRegular
