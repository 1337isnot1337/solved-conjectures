import Conjectures.GrinshpanTail
import Conjectures.GrinshpanRepair

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

variable {A : ℂ}

def Area (A : ℂ) (e : PowerSeries ℂ) :=
  ∀ n, (∑ i ∈ range n, ‖coeff i e‖ ^ 2) * 3 ≤ 1 - ‖A‖ ^ 2

theorem truncated (e f : PowerSeries ℂ) (j : ℕ) :
    ‖coeff (j+1) (X^2*e*f)‖^2 ≤
    (∑ i ∈ range j, ‖coeff i e‖ ^ 2) * ∑ i ∈ range j, ‖coeff i f‖ ^ 2 := by
  rw [mul_assoc]
  cases j with
  | zero => simp [coeff_X_pow_mul']
  | succ j =>
    rw [coeff_X_pow_mul (e*f) 2 j,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    have h := sum_mul_sq_le_sq_mul_sq (range (j+1))
      (fun i => ‖coeff i e‖) (fun i => ‖coeff (j-i) f‖)
    have ht := sum_range_reflect (fun i => ‖coeff i f‖^2) (j+1)
    simp only [Nat.add_sub_cancel] at ht
    rwa [ht] at h

theorem area_bound {e : PowerSeries ℂ} (he : Area A e) (hr : 0 < r)
    (hf : Major f (L (r+1))) (j : ℕ) :
    ‖coeff (j+1) (X^2*e*f)‖^2 ≤
      (1-‖A‖^2) * ((j:ℝ)^2 / (3*r*(2*j+r))) * B (r+1) j ^ 2 := by
  have h := show (∑ i ∈ range j, ‖coeff i f‖ ^ 2) ≤ ∑ i ∈ range j, B (r+1) i ^ 2 from
    sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (hf _) 2
  refine (truncated e f j).trans ?_
  have hn := positive (by omega : 0 < r+1) j
  have hi := show (∑ i ∈ range j, ‖coeff i e‖ ^ 2) ≤ (1-‖A‖^2) / 3 from
    (le_div_iff₀ (by norm_num)).mpr (he j)
  refine (mul_le_mul_of_nonneg_left (h.trans (tail hr j)) (sum_nonneg (fun _ _ => sq_nonneg _) :
    0 ≤ ∑ i ∈ range j, ‖coeff i e‖^2)).trans ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ (j:ℝ)^2/(r*(2*j+(r:ℝ)))*B (r+1) j ^ 2)).trans ?_
  field_simp
  exact le_rfl

end
end Grinshpan.Root
