import Definitions.Def_Prove2MeAbelianAmplification

open scoped Classical

open Prove2MeAbelianAmplification

theorem Prove2MeAbelianAmplification.uniform_bias :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type*) [CommGroup H] [Fintype H],
      1 < Fintype.card H → ∀ ε : ℝ, 0 < ε → ε < 1 →
        let R := precisionScale ε
        ∃ S : Finset H, S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
          (S.card : ℝ) ≤ C * Real.log (Fintype.card H) / ε^2 *
            Real.exp (C * Real.sqrt (R * Real.log R)) ∧
          ∀ χ : H →* ℂ, (∃ x, χ x ≠ 1) → ‖∑ s ∈ S, χ s‖ ≤ ε * S.card := by sorry
