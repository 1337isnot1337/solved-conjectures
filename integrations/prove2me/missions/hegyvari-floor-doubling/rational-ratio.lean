import Definitions.Def_Prove2MeFloorDoubling

open Prove2MeFloorDoubling

open scoped BigOperators

theorem Prove2MeFloorDoubling.rational_ratio (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hrat : ∃ r : ℚ, α / β = (r : ℝ))
    (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k) (hdyadic : ¬ (Dyadic α ∧ Dyadic β)) :
    StronglyComplete (rays α β) := by sorry
