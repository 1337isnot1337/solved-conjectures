import Definitions.Def_Prove2MeChromaticExtrema

open Prove2MeChromaticExtrema

theorem Prove2MeChromaticExtrema.simultaneous_maxima (r k : ℕ) (hk : 2 ≤ k) (hr : 4*k ≤ 3*r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), eligible r k G ∧
      edges G + k*n + k.choose 2 + correction r k = turan r (n+k) + k ∧
      ∃ ρ : ℝ, eig G ρ ∧
        ∀ H : SimpleGraph (Fin n), eligible r k H →
          edges H ≤ edges G ∧
          ∀ x : ℝ, eig H x → |x| ≤ ρ ∧ (|x| = ρ → Nonempty (H ≃g G)) := by sorry
