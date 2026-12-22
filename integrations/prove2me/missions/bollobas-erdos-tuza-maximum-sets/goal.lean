import Definitions.Def_Prove2MeDensityFolkman

open scoped Classical

open Prove2MeDensityFolkman

theorem Prove2MeDensityFolkman.small_witness :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ n : ℕ, 0 < n ∧ r ∣ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ)^3 * k * Real.log (2 * (k : ℝ)) ^ B ∧
        ∃ G : SimpleGraph (Fin n),
          (∀ S : Finset (Fin n), S.card = k + 1 → ¬ clique G S) ∧
          ∀ S : Finset (Fin n), n ≤ r * S.card →
            ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = k ∧ clique G T := by sorry
