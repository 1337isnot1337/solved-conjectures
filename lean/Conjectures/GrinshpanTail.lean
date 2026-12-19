import Conjectures.GrinshpanDelete

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

theorem increasing (hr : 0 < r) (j : ℕ) :
    B (r+1) (j+1) * (j+1:ℝ) = (r+(j+1:ℝ)) * B (r+1) j := by
  rw [bin_step,bin_ratio hr]
  field_simp

theorem term_sq (hr : 0 < r) (hi : k < j) :
    ((r:ℝ)*(2*j+r)) * B (r+1) k ^ 2 ≤
      (j:ℝ)^2 * (B (r+1) (k+1)^2 - B (r+1) k ^ 2) := by
  have hk : (k:ℝ)+1 ≤ j := by exact_mod_cast hi
  have hp := positive (by omega : 0 < r+1) k
  have hu := positive (by omega : 0 < r+1) (k+1)
  have hc : ((j:ℝ)+r)*B (r+1) k ≤ j*B (r+1) (k+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
    rw [mul_assoc (j:ℝ),increasing hr]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk)
      (mul_nonneg (show (0:ℝ) ≤ r by positivity) hp.le)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hc 2]

theorem tail (hr : 0 < r) (j : ℕ) :
    (∑ k ∈ range j, B (r+1) k ^ 2) ≤
    (j:ℝ)^2 / (r*(2*j+(r:ℝ))) * B (r+1) j ^ 2 := by
  have h := sum_le_sum (s:=range j) fun i hi => term_sq hr (mem_range.mp hi)
  rw [← mul_sum,← mul_sum,sum_range_sub (fun i => B (r+1) i ^ 2) j] at h
  have ht : (0:ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))

end
end Grinshpan.Root
