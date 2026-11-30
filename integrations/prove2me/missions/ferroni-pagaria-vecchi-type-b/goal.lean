import Definitions.Def_Prove2MeTypeB

open Prove2MeTypeB

open scoped BigOperators

theorem Prove2MeTypeB.negative_simple_roots :
    ∃ roots : (n : ℕ) → Fin (n-1) → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        StrictMono (roots n) ∧ (∀ i, roots n i < 0) ∧ (typeB n).leadingCoeff ≠ 0 ∧
        typeB n = Polynomial.C (typeB n).leadingCoeff *
          ∏ i, (Polynomial.X - Polynomial.C (roots n i))) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin (n-1)),
        roots (n+1) ⟨i.val, by omega⟩ < roots n i ∧
        roots n i < roots (n+1) ⟨i.val+1, by omega⟩) := by sorry
