import Conjectures.GrinshpanCauchy

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}


variable {j : ℕ}

def err (r z v : ℕ → ℂ) (j : ℕ) := r j + z j - v j

theorem mismatch (h : Recurs a r z v l) (j : ℕ) :
    ((a.d j + a.e j)/a.e j) • (l * z j) =
    (l * v j - v (j+1)) + l * err r z v j -
    (1/a.q (j+1)) • err r z v (j+1) := by
  have hx : err r z v (j+1) = a.q (j+1) •
      (l * (r j - (a.d j / a.e j) • z j) - v (j+1)) := by
    rw [err,h.2.2 j,sub_smul,one_smul,smul_sub]
    abel
  rw [hx,smul_smul,one_div,inv_mul_cancel₀ (a.qp j).ne',one_smul,
    add_div,div_self (a.ep j).ne',add_smul,one_smul,err,mul_sub,mul_add,
    mul_sub,mul_smul_comm]
  abel

theorem size_le (h : Recurs a r z v l) (j : ℕ) :
    size a z j ≤ ‖l * v j - v (j+1)‖ + ‖err r z v j‖ +
      ‖err r z v (j+1)‖ / a.q (j+1) := by
  have hd := a.dp j
  have he := a.ep j
  have hq := a.qp j
  have ht : size a z j = ‖((a.d j + a.e j)/a.e j) • (l * z j)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_mul,h.1,one_mul,size]
  rw [ht,mismatch h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_eq_div]
  exact add_le_add_left ((norm_add_le _ _).trans (by rw [norm_mul l,h.1,one_mul])) _

end
end Grinshpan.Flow
