import Definitions.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators

theorem Prove2MeBollobasErdosTuzaTransversals.induced_biclique_upper_bound (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n), ¬ HasInducedBiclique G s t →
        ∃ T : Finset (Fin n), Transversal G (c*n) T ∧
          (T.card : ℝ) ≤ C*n/Real.log (Real.log n) := by sorry
