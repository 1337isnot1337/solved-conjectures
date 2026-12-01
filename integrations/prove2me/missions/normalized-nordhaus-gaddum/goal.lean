import Definitions.Def_Prove2MeNormalizedNordhausGaddum

open Prove2MeNormalizedNordhausGaddum

open scoped BigOperators

theorem Prove2MeNormalizedNordhausGaddum.square_root_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n)),
    connectivity (by omega : 2 ≤ n) G + connectivity (by omega : 2 ≤ n) Gᶜ ≤
      2 - c / Real.sqrt n := by sorry
