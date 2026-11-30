import Definitions.Def_Prove2MeTriangleFreeCut

open Prove2MeTriangleFreeCut

open scoped BigOperators

theorem Prove2MeTriangleFreeCut.triangle_free_bipartization (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∃ c : Fin n → Bool, 25 * (sameColorOrderedEdges G c) ≤ 2*n^2 := by sorry
