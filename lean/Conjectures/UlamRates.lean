import Conjectures.UlamPotential

/-! A power bound on either side of a transition controls the decrease
needed in the greedy decomposition argument. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {m M F a n s t : ℝ}

theorem need_le (pm : 0 < m) (pM : 0 < M) (pF : 0 < F)
    (range : (m ≤ M ∧ a ≤ 5/6) ∨ (M ≤ m ∧ 7/6 ≤ a)) :
    need m M F ≤ (M/F)*(m/M)^a := by
  have pr := div_pos pm pM
  unfold need
  rw [← rpow_neg pr.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show max ((m/M)^(1/6:ℝ)) ((m/M)^(-(1/6:ℝ))) ≤ (m/M)^(a-1) from ?_)
    (div_pos pm pF).le) ?_
  · rcases range with ⟨small,lo⟩|⟨large,hi⟩
    · exact max_le (rpow_le_rpow_of_exponent_ge pr ((div_le_one pM).mpr small) (by linarith))
        (rpow_le_rpow_of_exponent_ge pr ((div_le_one pM).mpr small) (by linarith))
    · exact max_le (rpow_le_rpow_of_exponent_le ((one_le_div pM).mpr large) (by linarith))
        (rpow_le_rpow_of_exponent_le ((one_le_div pM).mpr large) (by linarith))
  rw [rpow_sub pr,rpow_one]
  apply le_of_eq
  field_simp

theorem need_power (pm : 0 < m) (pn : 0 < n)
    (range : (m ≤ n^s ∧ a ≤ 5/6) ∨ (n^s ≤ m ∧ 7/6 ≤ a)) :
    need m (n^s) (n^t) ≤ m^a * n^(s-t-s*a) := by
  refine (need_le pm (by positivity) (by positivity) range).trans_eq ?_
  rw [div_rpow pm.le (by positivity),rpow_sub pn (s-t),rpow_sub pn,rpow_mul pn.le]
  ring

end
end Ulam
