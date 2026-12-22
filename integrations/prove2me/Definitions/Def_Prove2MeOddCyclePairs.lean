import Mathlib

open scoped Classical

namespace Prove2MeOddCyclePairs

def feasible (n E p q : ℕ) : Prop :=
  q ≤ p ∧ p + q + 1 = n ∧ E ≤ (p+1).choose 2 + (q+1).choose 2

def familySizes {n : ℕ} (G : SimpleGraph (Fin n)) (l : ℕ) : Set ℕ :=
  {k | ∃ S : Finset (Sym2 (Fin n)), S ⊆ G.edgeFinset ∧ S.card = k ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
      ∃ v : Fin l ↪ Fin n, ∃ next : Fin l → Fin l,
        (∀ i, (next i).val = (i.val + 1) % l) ∧
        (∀ i, G.Adj (v i) (v (next i))) ∧
        (∃ i, e = s(v i, v (next i))) ∧ (∃ i, f = s(v i, v (next i)))}

end Prove2MeOddCyclePairs
