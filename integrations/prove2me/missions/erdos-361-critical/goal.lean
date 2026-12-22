import Definitions.Def_Prove2MeIntegerCutoffs

open Prove2MeIntegerCutoffs

theorem Prove2MeIntegerCutoffs.exact_size (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ q : ℕ, 0 < q → ¬ q ∣ t →
      (∀ j : ℕ, 0 < j → j < q → j ∣ t) →
      IsGreatest {m : ℕ | ∃ A : Finset ℕ, admissible t k A ∧ A.card = m}
        (maximumSize t k q) := by sorry
