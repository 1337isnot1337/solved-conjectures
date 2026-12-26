import Definitions.Def_Prove2MeErdosMoserBilevelSubgraphs

open Prove2MeErdosMoserBilevelSubgraphs

theorem Prove2MeErdosMoserBilevelSubgraphs.sharp_bilevel_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        (∃ t : ℕ, leadingTerm m - C * deficitScale m ≤ (t : ℝ) ∧
          ∀ (V : Type*) (G : SimpleGraph V), Finite V → Nat.card G.edgeSet = m →
            ∀ k : ℕ, k ≤ t → HasBilevelSize G k) ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m ∧
          ∀ k : ℕ, HasBilevelSize G k → (k : ℝ) ≤ leadingTerm m - c * deficitScale m := by sorry
