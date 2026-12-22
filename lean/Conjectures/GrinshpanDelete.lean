import Conjectures.GrinshpanWeighted

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

theorem bin_step (r j : ℕ) : B (r+1) (j+1) = B r (j+1) + B (r+1) j := by
  rw [← mass_eq,← mass_eq,mass,mass,Finset.Nat.sum_antidiagonal_succ]

theorem bin_ratio (hr : 1 ≤ r) (j : ℕ) :
    B r (j+1) = (r:ℝ)/(j+1) * B (r+1) j := by
  obtain _|r := r
  · omega
  rw [binomial,binomial,show r+(j+1)=r+1+j by omega,div_mul_eq_mul_div,
    eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0)]
  have ho := Nat.choose_succ_right_eq (r+1+j) j
  rw [show r+1+j-j=r+1 by omega] at ho
  rw [Nat.mul_comm _ (r+1)] at ho
  exact_mod_cast ho

theorem without_zero (h : Prefix c) (hc : coeff 0 c = 1) (hr : 1 ≤ r)
    (hf : Major f (L r)) (j : ℕ) :
    ‖coeff (j+1) (c*f) - coeff (j+1) f‖ ≤ B (r+1) j := by
  let S := (antidiagonal (j+1)).erase (0,j+1)
  have he : (0,j+1) ∈ antidiagonal (j+1) := mem_antidiagonal.mpr (zero_add _)
  have hx : mass r S = B (r+1) j := by
    have ht := mass_eq r (j+1)
    rw [mass,← add_sum_erase _ _ he,bin_step] at ht
    exact add_left_cancel ht
  have hy : energy r c S ≤ B (r+1) j := by
    have ht := energy_le h hr (j+1)
    rw [energy,← add_sum_erase _ _ he,bin_step,hc,norm_one,one_pow,one_mul] at ht
    exact le_of_add_le_add_left ht
  have hz := (weighted_sq c hf S).trans (mul_le_mul_of_nonneg_right hy (mass_nn r S))
  rw [hx] at hz
  have hn := positive (by omega : 0 < r+1) j
  rw [coeff_mul,← add_sum_erase _ _ he,hc,one_mul,add_sub_cancel_left]
  nlinarith

end
end Grinshpan.Root
