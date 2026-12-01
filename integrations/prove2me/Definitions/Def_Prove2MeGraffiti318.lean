import Mathlib

namespace Prove2MeGraffiti318

def TotalDominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ D, G.Adj v w

def MinimalTotalDominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  TotalDominates G D ∧ ∀ E : Finset V, E ⊂ D → ¬ TotalDominates G E

noncomputable def missingEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Gᶜ.edgeSet.ncard

noncomputable def evenDistanceCount {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : V => Even (G.dist v w))).card

end Prove2MeGraffiti318
