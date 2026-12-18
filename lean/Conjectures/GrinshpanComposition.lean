import Conjectures.GrinshpanCoordinates

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

theorem column_bound (h : Controlled f g P) (hk : 0 < k) (hp : k ≤ P) (hn : P < n) :
    ‖coeff n (initial f (g^k) P)‖ ≤ weight n P k := by
  rw [coordinate,ite_eq_right (hp.trans_lt hn).ne',zero_add,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul]
  exact bound (h k hk hp) hk hp hn

theorem zero_column (f g : PowerSeries ℂ) (P : ℕ) (hn : 0 < n) :
    coeff n (initial f (g^0) P) = 0 := by
  rw [pow_zero,initial_coeff]
  refine sum_eq_zero fun i _ => ?_
  obtain _|i := i
  · rw [pow_zero,coeff_one n,ite_eq_right hn.ne',mul_zero]
  rw [coeff_one,ite_eq_right (by omega),zero_mul]

/-- Arbitrary complex coefficients of the outer polynomial, with no
restriction on its constant term. -/
theorem composition (hf : constantCoeff f = 0) (h1 : coeff 1 f = 1)
    (h : Controlled f g P) (q : PowerSeries ℂ) (hn : P < n) :
    ‖coeff n (initial f q P)‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (initial f q P)‖ := by
  have he := congrArg (coeff n) (reconstruct hf h1 h q)
  have hr : Icc 1 P = (range (P+1)).filter (fun k => 0 < k) := by
    ext k
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  rw [map_sum] at he
  rw [he,hr,sum_filter]
  refine norm_sum_le_of_le _ fun k hk => ?_
  rw [coeff_C_mul]
  by_cases hp : 0 < k
  · rw [ite_eq_left hp,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (column_bound h hp (Nat.le_of_lt_succ (mem_range.mp hk)) hn)
      (norm_nonneg _)
  rw [ite_eq_right hp,show k = 0 by omega,zero_column f g P (by omega),mul_zero,norm_zero]

end
end Grinshpan
