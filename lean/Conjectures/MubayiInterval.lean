import Conjectures.MubayiIntervals
import Conjectures.MubayiFlex

/-! Intervals strictly inside the two numerical windows. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

theorem below_405 :
    ∃ a b : ℝ, 2/5 < a ∧ a < b ∧ b < 81/200 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x := by
  obtain ⟨δ,hd,hf⟩ := flexibility
  exact interval_low hd hf

theorem below_three_sevenths :
    ∃ a b : ℝ, 5/12 < a ∧ a < b ∧ b < 3/7 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x := by
  obtain ⟨δ,hd,hf⟩ := flexibility
  exact interval_mid hd hf

theorem infinitely_many :
    {x : ℝ | 5/12 < x ∧ x < 3/7 ∧ ¬ IsJump 3 x}.Infinite := by
  obtain ⟨δ,hd,hf⟩ := flexibility
  exact infinite_mid hd hf

end
end LiuMubayiNonjump.Canopy
