import Definitions.Def_Prove2MeErdosThresholdMantel

open Prove2MeErdosThresholdMantel

theorem Prove2MeErdosThresholdMantel.degree_book_bound
    (n : ℕ) (G : SimpleGraph (Fin n)) (h : n ^ 2 < 4 * G.edgeSet.ncard) :
    4 * G.edgeSet.ncard ^ 2 ≤ n * degreeSquareSum G ∧
    ∃ u v : Fin n, G.Adj u v ∧
      3 * degreeSquareSum G ≤
        G.edgeSet.ncard * (3 * ((G.neighborSet u).ncard + (G.commonNeighbors u v).ncard) + n) := by sorry
