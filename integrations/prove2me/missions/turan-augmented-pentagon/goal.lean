import Definitions.Def_Prove2MeAugmentedUpper

open Prove2MeAugmentedUpper

theorem Prove2MeAugmentedUpper.upper_bound (r m : ℕ) (hr : 2 ≤ r) (F : SimpleGraph (Fin m))
    (h3 : F.Colorable 3) (h2 : ¬ F.Colorable 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : Finset (Finset (Fin n)),
      (∀ U ∈ H, U.card = r) → ¬ containsCopy r F H →
      (H.card : ℝ) ≤ (1 / (r : ℝ) + ε) * (n.choose r : ℝ) := by sorry
