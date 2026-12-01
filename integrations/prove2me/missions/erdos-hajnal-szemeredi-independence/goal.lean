import Definitions.Def_Prove2MeErdosHajnalVectorColoring

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

theorem Prove2MeErdosHajnalVectorColoring.finite_vector_bound {V : Type*} (G : SimpleGraph V) (hV : Nonempty (V ↪ ℝ))
    (h : ∃ t : ℝ, 1 < t ∧ ∀ S : Finset V, VectorColor (G.induce (S : Set V)) t) :
    ∃ color : V → ℕ, ∀ u v, G.Adj u v → color u ≠ color v := by sorry
