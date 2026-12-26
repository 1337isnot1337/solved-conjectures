import Definitions.Def_Prove2MeErdosFaudreeRousseauSchelpTreeSplits

open Prove2MeErdosFaudreeRousseauSchelpTreeSplits

theorem Prove2MeErdosFaudreeRousseauSchelpTreeSplits.gap_threshold_and_missing_size_bounds :
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ h w : ℕ, 1 ≤ h → 1 ≤ w →
        ∃ N : ℕ, IsLeast (gapOrders h w) N ∧
          (2 * (h : ℝ) + w - C) * 3 ^ h ≤ (N : ℝ) ∧
          2 * N + 1 ≤ (4 * h + 2 * w - 1) * 3 ^ h) ∧
      (∀ w : ℕ, 1 ≤ w → IsLeast (gapOrders 0 w) (w + 1)) ∧
      ∀ (n h w a b : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
        HasGap T h w a → HasGap T h w b →
        let B : ℝ := 2 * (h : ℝ) + w
        B + min |(a : ℝ) - (b : ℝ)| (B / 3) - C ≤ (n : ℝ) / 3 ^ h) ∧
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ε < 4 * (3 : ℝ) ^ r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧
        ∀ h : ℕ, h₀ ≤ h → ∀ u : ℝ, 0 ≤ u → u ≤ (4 * (3 : ℝ) ^ r - ε) * h →
          let cap := ⌊(2 * (3 : ℝ) ^ r * h + u) * 3 ^ h⌋₊
          let scale := (h : ℝ) ^ r * (1 + u)
          (∀ n : ℕ, h ≤ n → n ≤ cap → ∀ G : SimpleGraph (Fin n),
            G.IsAcyclic → ((missingSizes G h).ncard : ℝ) ≤ C * scale) ∧
          ((1 ≤ r ∨ 4 ≤ u) → ∃ n : ℕ, h ≤ n ∧ n ≤ cap ∧
            ∃ T : SimpleGraph (Fin n), T.IsTree ∧
              c * scale ≤ ((missingSizes T h).ncard : ℝ)) := by sorry
