import Definitions.Def_Prove2MeSidonFourBasis

open Prove2MeSidonFourBasis

theorem Prove2MeSidonFourBasis.exists_sidon_four_basis :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∈ A ∧ UniquePairSums A ∧
      HasCountingExponent A (1 / 3) ∧ HasLeastOrder A 4 ∧
      (∀ F : Set ℕ, F.Finite → F ⊆ A →
        (F.Nonempty → HasLeastOrder (A \ F) 5) ∧
        HasCountingExponent (missingTriples (A \ F)) (1 / 2)) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ δ : ℝ, 0 < δ ∧
        ∀ F : Set ℕ, F.Finite → F ⊆ A →
          ∃ C Y₀ : ℝ, 0 < C ∧ 1 ≤ Y₀ ∧
          ∀ Y a b : ℝ, Y₀ ≤ Y → Y ≤ a → a ≤ b → b ≤ 2 * Y → Y ^ γ ≤ b - a →
            (intervalCount (missingTriples (A \ F)) a b : ℝ) ≤
              C * (b - a) * Y ^ (-δ) := by sorry
