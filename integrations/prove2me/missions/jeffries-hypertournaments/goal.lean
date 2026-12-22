import Definitions.Def_Prove2MePolynomialHypertournaments

open Prove2MePolynomialHypertournaments

theorem Prove2MePolynomialHypertournaments.polynomial_scores (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ n : ℕ, r ≤ n → ∀ ρ : Ranks n,
      ∃ (F : ℕ) (L : Fin n → Fin F → ℕ), 0 < F ∧ F ≤ C * n ^ r ∧ layered L ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i : ↥S,
          (S.card : ℤ) * wins L S i = (F : ℤ) ^ S.card + S.card * score ρ S i := by sorry
