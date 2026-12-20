import Conjectures.MubayiInterval
import Conjectures.MubayiLeft

/-! Non-jumps of simple 3-graphs below 4/9. The finite chain gives
the point below one third. Finite trees and cones give the intervals. -/

namespace LiuMubayiNonjump
open Canopy

theorem nonjump_intervals :
    (∃ x : ℝ, 0.33025 < x ∧ x < 0.331 ∧ ¬ IsJump 3 x) ∧
    (∃ a b : ℝ, 2/5 < a ∧ a < b ∧ b < 81/200 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x) ∧
    (∃ a b : ℝ, 5/12 < a ∧ a < b ∧ b < 3/7 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Ico (4/9-ε) (4/9), ¬ IsJump 3 x :=
  ⟨liu_mubayi_nonjump_below_one_third,below_405,below_three_sevenths,left_neighborhood⟩

end LiuMubayiNonjump
