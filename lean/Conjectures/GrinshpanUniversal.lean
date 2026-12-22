import Conjectures.GrinshpanCoarse
import Conjectures.GrinshpanWindow

namespace Grinshpan.Scalar
open Finset
noncomputable section


variable {p j : ℕ}

theorem scale {D E H A : ℚ} (hd : 10 ≤ D) (he : E = D-2)
    (hh : 0 < H) (ha : 10*H ≤ A) :
    2*D*E*H/(D+E)^2 * (16/A + 2/(E*H)) < 1 := by
  have h0 : 0 < D := by linarith
  have h1 : 0 < E := by linarith
  have h2 : 0 < A := by linarith
  have ht : 2*D*E*H/(D+E)^2 ≤ H/2 := by
    field_simp
    nlinarith [sq_nonneg (D-E)]
  have hx : 2*D*E*H/(D+E)^2 * (16/A) ≤ 4/5 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 16/A)).trans ?_
    field_simp
    linarith
  have hy : 2*D*E*H/(D+E)^2 * (2/(E*H)) < 1/5 := by
    field_simp
    rw [he]
    nlinarith
  rw [mul_add]
  linarith

theorem universal (hp : 10 ≤ p) (hj : j ≤ 19*p) {H Q : ℚ} (hh : 0 < H)
    (hh' : p*H ≤ W p j) (hq : Q ≤ 1) : testWith p j H Q < 1 := by
  have h3 : 3 ≤ p := by omega
  have ht : (10:ℚ) ≤ p := by exact_mod_cast hp
  have hd : 10 ≤ d p j := by rw [d]; exact_mod_cast (show 10 ≤ p+j by omega)
  have he : e p j = d p j - 2 := by
    rw [e,d,show p-2+j=p+j-2 by omega,Nat.cast_sub (by omega : 2 ≤ p+j)]
    norm_num
  have hh'' := (mul_le_mul_of_nonneg_right ht hh.le).trans hh'
  have he' : 0 < e p j := by linarith
  have hd' : 0 < d p j := by linarith
  refine lt_of_le_of_lt ?_ (scale hd he hh hh'')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := div_le_div_of_nonneg_right (first_cost hp hj hq) (weight_pos h3 j).le
  refine (add_le_add h₁ (second_cost h3 j (mul_pos he' hh))).trans ?_
  rw [← add_assoc,← add_div]
  norm_num

end
end Grinshpan.Scalar
