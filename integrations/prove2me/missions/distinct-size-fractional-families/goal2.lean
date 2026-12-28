import Definitions.Def_Prove2MeFractionalFamilies

open Prove2MeFractionalFamilies

theorem Prove2MeFractionalFamilies.exceptional_bound (θ : ℚ) (hθ : 0 < θ) (h1 : θ < 1) (n : ℕ) (F : Family n) (hs : Sizes F)
    (he : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → ((A ∩ B).card : ℚ) = θ * B.card) :
    (F.card : ℝ) ≤ 2 * Real.sqrt (3 * (1 - (θ : ℝ)) * n / θ) + 1 := by sorry
