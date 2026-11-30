import Definitions.Def_Prove2MeCirculantPermanents

open Prove2MeCirculantPermanents

open scoped BigOperators

theorem Prove2MeCirculantPermanents.quadratically_many_values  :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧ ∀ p ≥ P₀, p.Prime →
      c * (p : ℝ)^2 ≤ (permanentValues p).card := by sorry
