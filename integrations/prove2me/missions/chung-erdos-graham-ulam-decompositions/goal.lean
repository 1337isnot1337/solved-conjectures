import Definitions.Def_Prove2MeChungErdosGrahamUlamDecompositions

open Prove2MeChungErdosGrahamUlamDecompositions

theorem Prove2MeChungErdosGrahamUlamDecompositions.eventual_exact_maxima :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest (kGraphMinima n 2) ((2 * n - 1) / 3) ∧
      IsGreatest (fullFamilyMinima n) (familyValue n)) ∧
    ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest (kGraphMinima n k) (familyValue n) := by sorry
