import Definitions.Def_Prove2MeOddCyclePairs

open scoped Classical

open Prove2MeOddCyclePairs

theorem Prove2MeOddCyclePairs.exact_minimum :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n l j : ℕ, N ≤ n → 7 ≤ l → Odd l →
      (l : ℝ) ≤ c * n → 1 ≤ j → (j : ℝ) ≤ c * n →
      let E := n^2 / 4 + j
      ∃ p q : ℕ, feasible n E p q ∧
        (∀ a b : ℕ, feasible n E a b → p ≤ a) ∧
        IsLeast {k : ℕ | ∃ G : SimpleGraph (Fin n),
          E ≤ G.edgeFinset.card ∧ IsGreatest (familySizes G l) k}
          (E - (q+1).choose 2) := by sorry
