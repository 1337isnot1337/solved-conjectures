import Definitions.Def_Prove2MeErdosPurdyTriangleShapes

open Filter Prove2MeErdosPurdyTriangleShapes

theorem Prove2MeErdosPurdyTriangleShapes.eventual_maxima_in_even_dimensions :
    ∀ r : ℕ, 3 ≤ r → ∀ᶠ n : ℕ in atTop,
      ∃ C A S : ℤ,
        IsGreatest (partitionScores r n (rigidScore n)) C ∧
        IsGreatest (partitionScores r n (regularScore n)) A ∧
        IsClassMaximum (2 * r) n {1} C True ∧
        IsGreatest (classCounts (2 * r) n (Set.Ioi 0) 1 1 1) A ∧
        IsClassMaximum (2 * r) n (Set.Ioi 0) S (S = A) ∧
        (4 ≤ r → S = A) ∧
        (r = 3 → ∀ k j : ℕ, ∀ σ : ℤ, j ≤ 6 → (σ = 1 ∨ σ = -1) →
          (n : ℤ) = 12 * (k : ℤ) + σ * (j : ℤ) →
          let wins := 1 ≤ j ∧ j ≤ 3 ∧ 1 < k ∧ ¬ Nat.Prime k
          (A < S ↔ wins) ∧
          (wins → S = exceptionalScore k j σ) ∧
          (¬ wins → S = A)) := by sorry
