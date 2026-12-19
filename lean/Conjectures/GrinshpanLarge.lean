import Conjectures.GrinshpanFinite

namespace Grinshpan.Scalar
open Finset
noncomputable section


/-- Large-degree bound after the variance and ratio estimates in `4. -/
theorem large {p j s : ℝ} (hp : 7 ≤ p) (hj : 0 ≤ j) (hw : j ≤ 19*p)
    (hs : s ≤ (1+j/(2*p-3)) * (1+j/(2*p-4))) :
    (6+3*s)/(2*p*(p+j-1)) + 1/(p+j-1)^2 < 1 := by
  have h : 0 < p := by linarith
  have ha : 0 ≤ j / p := div_nonneg hj h.le
  have hb : j / p ≤ 19 := (div_le_iff₀ h).mpr hw
  have hv : s ≤ (1+j/p)^2 := by
    rw [sq]
    refine hs.trans (mul_le_mul (add_le_add_right ?_ 1) (add_le_add_right ?_ 1) ?_ ?_)
    · exact div_le_div_of_nonneg_left hj h (by linarith)
    · exact div_le_div_of_nonneg_left hj h (by linarith)
    · have : 0 < 2*p-4 := by linarith
      positivity
    · positivity
  have hc : 6 + 3*s ≤ 66 * (1+j/p) := by
    nlinarith [mul_nonneg (show 0 ≤ 1+j/p by linarith) (sub_nonneg.mpr hb)]
  have hd : (6+3*s)/(2*p*(p+j-1)) ≤ 9/10 := by
    have hy : 0 < p+j-1 := by linarith
    apply (div_le_iff₀ (by positivity : 0 < 2*p*(p+j-1))).mpr
    refine hc.trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 49 ≤ p^2 by nlinarith) hy.le]
  have he : 1/(p+j-1)^2 < 1/10 := by
    have : 10 < (p+j-1)^2 := by nlinarith
    exact one_div_lt_one_div_of_lt (by norm_num) this
  linarith

end
end Grinshpan.Scalar
