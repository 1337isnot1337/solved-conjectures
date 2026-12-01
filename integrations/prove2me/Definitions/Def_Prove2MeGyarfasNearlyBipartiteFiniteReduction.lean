import Mathlib

namespace Prove2MeGyarfasNearlyBipartiteFiniteReduction

def Independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def NearlyBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ t : ℕ, ∀ S : Finset V, S.card=2*t →
    ∃ T : Finset V, T ⊆ S ∧ T.card=t ∧ Independent G T

def DeleteFive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : Finset V, D.card ≤ 5 ∧ ∃ col : V → Bool,
    ∀ u v, u ∉ D → v ∉ D → G.Adj u v → col u ≠ col v

end Prove2MeGyarfasNearlyBipartiteFiniteReduction
