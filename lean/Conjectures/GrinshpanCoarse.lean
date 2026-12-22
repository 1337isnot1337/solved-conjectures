import Conjectures.GrinshpanMass

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

theorem tail_bound (hp : 10 ≤ p) (hj : j ≤ 19*p) : tailBound p j ≤ 2 := by
  have hp' : (10:ℚ) ≤ p := by exact_mod_cast hp
  have hj' : (j:ℚ) ≤ 19*p := by exact_mod_cast hj
  have ha : 0 < 2*(p:ℚ)-3 := by linarith
  have hb : 0 < 2*(j:ℚ)+2*p-3 := by linarith [show 0 ≤ (j:ℚ) by positivity]
  apply (div_le_iff₀ (by positivity : 0 < 3*(2*(p:ℚ)-3)*(2*(j:ℚ)+2*p-3))).mpr
  nlinarith [mul_nonneg (show 0 ≤ (j:ℚ) by positivity)
    (show 0 ≤ 12*(2*(p:ℚ)-3)-j by linarith),sq_nonneg (2*(p:ℚ)-3)]

theorem source_bound (hp : 10 ≤ p) : source p ≤ 6 := by
  rw [source,ite_eq_right (by omega),invGamma]
  have h : 0 < p := by omega
  apply (div_le_iff₀ (by positivity : (0:ℚ) < p)).mpr
  exact_mod_cast (by omega : 3*(2*p-1) ≤ 6*p)

theorem first_cost (hp : 10 ≤ p) (hj : j ≤ 19*p) {Q : ℚ} (hq : Q ≤ 1) :
    (1 + tailBound p j / 3) * source p + left j * Q ≤ 13 := by
  have h : 0 ≤ source p := by unfold source invGamma; split <;> positivity
  have hi : 0 ≤ left j ∧ left j ≤ 3 := by unfold left; split <;> norm_num
  nlinarith [source_bound hp,mul_le_mul_of_nonneg_left hq hi.1,
    mul_le_mul_of_nonneg_right (tail_bound hp hj) h]

theorem second_cost (hp : 3 ≤ p) (j : ℕ) {t : ℚ} (ht : 0 < t) :
    (zeroBound p j + right j * (1 + W p (j+1)/t)) / W p (j+1) ≤
      3 / W p j + 2/t := by
  have hi : right j ≤ 2 := by unfold right; split <;> norm_num
  have hn := weight_pos hp j
  have hk := weight_pos hp (j+1)
  rw [add_div]
  have h := zero_cost hp j
  have hv : right j * (1 + W p (j+1) / t) / W p (j+1) ≤
      2 / W p j + 2/t := by
    calc
      _ ≤ 2 * (1 + W p (j+1) / t) / W p (j+1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity)) hk.le
      _ = 2 / W p (j+1) + 2/t := by field_simp
      _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hn (growing hp j)) _
  refine (add_le_add h hv).trans ?_
  rw [← add_assoc,← add_div]
  norm_num

end
end Grinshpan.Scalar
