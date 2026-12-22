import Conjectures.GrinshpanScalarRecursion
import Conjectures.GrinshpanUniversal

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

theorem q_next (hp : 3 ≤ p) (j : ℕ) :
    q p (j+1) = (e p j * h p j)/(W p (j+1) + e p j * h p j) := by
  have hw := weight_pos hp (j+1)
  have hh := h_pos hp j
  have he := e_pos hp j
  rw [q,recurrence hp]
  field_simp
  ring

theorem q_zero (hp : 3 ≤ p) : q p 0 = 0 := by
  have ht : (0:ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  simp [q,d,initial hp,h_start hp,ht.ne']

theorem q_pos (hp : 3 ≤ p) (j : ℕ) : 0 < q p (j+1) := by
  rw [q_next hp]
  have hw := weight_pos hp (j+1)
  have hh := h_pos hp j
  have he := e_pos hp j
  positivity

theorem q_le (hp : 3 ≤ p) (j : ℕ) : q p j ≤ 1 := by
  rw [q]
  exact sub_le_self _ (div_nonneg (weight_pos hp _).le
    (mul_pos (d_pos hp _) (h_pos hp _)).le)

theorem q_inv (hp : 3 ≤ p) (j : ℕ) :
    1 / q p (j+1) = 1 + W p (j+1)/(e p j * h p j) := by
  rw [q_next hp]
  have hh := h_pos hp j
  have he := e_pos hp j
  rw [one_div,inv_div,add_div,div_self (mul_pos he hh).ne',add_comm]

/-- Corrected inequality (17), including every degree in the unbounded range. -/
theorem all_tests (hw : Window p (j+1)) : repaired p j < 1 := by
  by_cases hs : p < 10
  · exact (window_finite hs hw).2.2.2.2.2.2
  have hp : 10 ≤ p := by omega
  have h3 : 3 ≤ p := by omega
  have hj : j ≤ 19*p := by unfold Window at hw; omega
  exact universal hp hj (h_pos h3 j) (h_le h3 j) (q_le h3 j)

end
end Grinshpan.Scalar
