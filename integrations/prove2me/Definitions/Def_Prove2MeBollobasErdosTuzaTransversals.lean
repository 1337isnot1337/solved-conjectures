import Mathlib

namespace Prove2MeBollobasErdosTuzaTransversals

def MaximalIndependent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
  ∀ u : V, u ∉ S → ∃ v ∈ S, G.Adj u v

def Transversal {V : Type*} (G : SimpleGraph V) (minSize : ℝ) (T : Finset V) : Prop :=
  ∀ S : Finset V, MaximalIndependent G S → minSize ≤ (S.card : ℝ) →
    ∃ u, u ∈ T ∧ u ∈ S

def HasInducedBiclique {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ f : Fin (s+t) ↪ V, ∀ i j, G.Adj (f i) (f j) ↔
    ((i.val < s ∧ s ≤ j.val) ∨ (j.val < s ∧ s ≤ i.val))

end Prove2MeBollobasErdosTuzaTransversals
