import Mathlib

namespace Prove2MeErdosHararyKlawe

def ResidualOn {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ → Set V → Prop
  | 0, S => Nonempty (SimpleGraph.Iso (G.induce S) (SimpleGraph.completeGraph (Fin n)))
  | k + 1, S =>
      S.Nonempty ∧ ∀ v ∈ S, ResidualOn G n k {w ∈ S | w ≠ v ∧ ¬ G.Adj v w}

def IsConnectedResidual (m n : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ResidualOn G n m Set.univ

def productGraph (m n : ℕ) : SimpleGraph (Fin (m + 1) × Fin (n + m)) :=
  SimpleGraph.boxProd (SimpleGraph.completeGraph (Fin (m + 1)))
    (SimpleGraph.completeGraph (Fin (n + m)))

end Prove2MeErdosHararyKlawe
