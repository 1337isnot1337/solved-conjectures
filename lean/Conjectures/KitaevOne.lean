import Conjectures.KitaevBipartite
import Conjectures.KitaevLeaves

/-! Kitaev's half-order bound when every independent set has surplus
at most one. The input word can have unequal multiplicities. -/

namespace KitaevTours
open Finset Surplus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem Surplus.Optimum.one_word {A : Finset V} (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases ne : (univ \ (A ∪ neighbors G A)).Nonempty
  · exact h.one_nonempty one ne D hn
  exact h.one_empty one ne D hn

theorem Represents.one_surplus (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (small : ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) →
      X.card ≤ (neighbors G X).card + 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨X,h⟩ := exists_optimum G
  by_cases e : X.card = (neighbors G X).card + 1
  · exact h.one_word e hw.orientation hn
  apply hw.zero_surplus hn
  intro Y _
  have := small X h.independent
  have := h.maximal Y
  omega

end KitaevTours
