import Definitions.Def_Prove2MeMulticolorSteinerSails

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

theorem Prove2MeMulticolorSteinerSails.linear_threshold (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n a : ℕ, ∀ F : System n, Linear F →
      (∀ S : Finset (Fin n), (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) →
      ∀ color : Block F → Fin t, sailCount color Finset.univ=0 →
        (n : ℝ) ≤ C*(a : ℝ)^(2-((2 : ℝ)^t)⁻¹) := by sorry
