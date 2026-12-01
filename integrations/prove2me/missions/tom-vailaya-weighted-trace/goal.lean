import Definitions.Def_Prove2MeTomVailayaWeightedTrace

open Prove2MeTomVailayaWeightedTrace

open scoped BigOperators

theorem Prove2MeTomVailayaWeightedTrace.weighted_trace (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (G : SimpleGraph (Fin n)) (hG : UnitInterval G) (q : ℝ) (x : Fin m → ℝ) :
    closure G q x = ∑ j ∈ Finset.Ico 1 n, diagonal G j q x := by sorry
