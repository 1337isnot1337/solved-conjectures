import Mathlib

namespace Prove2MeEdgeStableForest

def rankAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Set (Fin n) → Prop
  | 0, A => A.Nonempty
  | d+1, A => ∃ z : Fin n,
      rankAtLeast G d {x ∈ A | G.Adj z x} ∧
      rankAtLeast G d {x ∈ A | ¬ G.Adj z x}

def containsForest {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin m ↪ Fin n, ∀ i j, F.Adj i j ↔ G.Adj (f i) (f j)

end Prove2MeEdgeStableForest
