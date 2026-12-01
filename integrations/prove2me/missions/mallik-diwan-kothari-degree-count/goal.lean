import Definitions.Def_Prove2MeMinimalExtendableDegreeCount

open Prove2MeMinimalExtendableDegreeCount

open scoped BigOperators

theorem Prove2MeMinimalExtendableDegreeCount.all_orders_counterexamples (k n : ℕ) (hk : 3 ≤ k) (he : Even n) (hl : 4*k+4 ≤ n) (hu : n ≤ 6*k-2) :
    ∃ G : SimpleGraph (Fin n), Bipartite G ∧ MinimalExtendable G k ∧
      (2*(k : ℤ)-1) * (degreeCount G (k+1) : ℤ) <
        2*((G.edgeSet.ncard : ℤ) - n + 2*(k : ℤ)) := by sorry
