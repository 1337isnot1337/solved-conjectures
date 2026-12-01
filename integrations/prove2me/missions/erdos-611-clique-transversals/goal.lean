import Definitions.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators

theorem Prove2MeBollobasErdosTuzaTransversals.near_linear_lower_bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        (∀ S : Finset (Fin n), MaximalIndependent G S → c*n ≤ (S.card : ℝ)) ∧
        ∀ T : Finset (Fin n), Transversal G 0 T →
          (n : ℝ)*Real.exp (-C*Real.sqrt (Real.log n*Real.log (Real.log n))) ≤ (T.card : ℝ) := by sorry
