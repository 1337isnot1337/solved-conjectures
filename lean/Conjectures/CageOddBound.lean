import Conjectures.CageOddSeries

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

variable {s : ℕ} {b x t : ℝ}

theorem series_bound (hs : 0 < s) (hb : 0 ≤ b) (h1 : b ≤ 3/4) (hx : |x| ≤ 2)
    (hf : F b s x = 0) (ht : |t| ≤ 3/4) :
    |series t x s - 1/(1-t*x+t^2)| ≤ 128*|t|^s := by
  have d := denominator hx ht
  have dp : 0 < 1-t*x+t^2 := lt_of_lt_of_le (by norm_num) d
  have q := congrArg abs (residual hs hf dp.ne')
  simp only [abs_mul,abs_pow,abs_of_pos dp] at q
  have Bt : |b+t| ≤ 2 := by
    have a := abs_add_le b t
    rw [abs_of_nonneg hb] at a
    linarith
  have last := last_bound hs hb h1 hx hf
  have r := mul_le_mul (mul_le_mul_of_nonneg_right Bt (pow_nonneg (abs_nonneg t) s))
    last (abs_nonneg _) (by positivity)
  rw [← q] at r
  linarith only [r,mul_le_mul_of_nonneg_right d
    (abs_nonneg (series t x s - 1/(1-t*x+t^2)))]

theorem even_series (t x : ℝ) (s : ℕ) :
    (∑ j ∈ range s, p j x * (if Even j then t^j else 0)) =
      (series t x s + series (-t) x s)/2 := by
  rw [series,series,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j with h|h
  · rw [ite_eq_left h,h.neg_pow]
    ring
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_pow]
  ring

theorem even_limit (hx : |x| ≤ 2) (ht : |t| ≤ 3/4) :
    (1/(1-t*x+t^2) + 1/(1-(-t)*x+(-t)^2))/2 =
      (1+t^2)/((1+t^2)^2-t^2*x^2) := by
  have dp : 0 < 1-t*x+t^2 := lt_of_lt_of_le (by norm_num) (denominator hx ht)
  have dm : 0 < 1-(-t)*x+(-t)^2 :=
    lt_of_lt_of_le (by norm_num) (denominator hx (by rwa [abs_neg]))
  rw [show (1+t^2)^2-t^2*x^2 = (1-t*x+t^2)*(1-(-t)*x+(-t)^2) by ring]
  rw [div_add_div 1 1 dp.ne' dm.ne',div_right_comm]
  congr 1
  ring

end
end MooreGap.Cage.Odd
