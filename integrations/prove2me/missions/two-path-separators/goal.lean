import Definitions.Def_Prove2MePlanarSeparators

open Prove2MePlanarSeparators

theorem Prove2MePlanarSeparators.no_balanced_pair : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), Planar G ∧
      ∀ P Q : Set (Fin n), Shortest G ∅ P → (Shortest G ∅ Q ∨ Shortest G P Q) →
        ∃ S : Finset (Fin n), Disjoint (S : Set (Fin n)) (P ∪ Q) ∧
          (G.induce (S : Set (Fin n))).Connected ∧ (1/2 + c) * n < (S.card : ℝ) := by sorry
