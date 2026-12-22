import Conjectures.UlamOddRate
import Conjectures.UlamChoose

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem rate_bounds (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n) (d : ℕ) :
    1 ≤ twoRate d n m ∧ (m:ℝ)^2/n^(arity d) ≤ twoRate d n m ∧
      scale d n m*log n/denom d n (scale d n m) ≤ twoRate d n m := by
  have h : 0 < log n := by linarith
  have ht := scale_pos hn hm d
  have a : 0 < denom d n (scale d n m) := lt_of_lt_of_le zero_lt_one (denom_one ..)
  have p : 0 ≤ (m:ℝ)^2/n^(arity d) := by positivity
  have v : 0 ≤ scale d n m*log n/denom d n (scale d n m) := by positivity
  unfold twoRate
  exact ⟨by linarith,by linarith,by linarith⟩

theorem max_bounds (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (he : x = max 1 (scale d n m)) :
    x*x^(arity d)/n ≤ twoRate d n m ∧ x*log n/denom d n x ≤ twoRate d n m := by
  obtain ⟨a,b,c⟩ := rate_bounds hn hm hl d
  rw [random_value hn] at b
  rw [he]
  rcases le_total 1 (scale d n m) with h|h
  · rw [max_eq_right h]
    exact ⟨b,c⟩
  rw [max_eq_left h,one_pow,one_mul,one_mul]
  have k : log n ≤ denom d n 1 := by
    unfold denom
    rw [one_pow,div_one]
    have v := log_le_log (show (0:ℝ) < n by positivity)
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hl)
    linarith only [v,le_max_right (0:ℝ) (log (n*log n))]
  exact ⟨((div_le_one (by positivity : (0:ℝ)<n)).mpr
    (by exact_mod_cast hn)).trans a,
    ((div_le_one (by linarith : 0 < denom d n 1)).mpr k).trans a⟩

theorem rate_exp (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (he : x = max 1 (scale d n m)) :
    x*x^(arity d)/n * exp (denom d n x / 2) ≤ 6*twoRate d n m := by
  have hx : 1 ≤ x := he.symm ▸ le_max_left _ _
  have p : 0 < x := by linarith
  have l : 0 < log n := by linarith
  have pos : 0 < (n:ℝ) := by positivity
  have pow : 0 < (n:ℝ)*log n/x^(arity d) := by positivity
  obtain ⟨r,q⟩ := max_bounds hn hm hl he
  by_cases a : log (n*log n/x^(arity d)) ≤ 0
  · have s : denom d n x = 1 := by simp only [denom,max_eq_left a,add_zero]
    rw [s]
    have e := (exp_le_exp.mpr (show (1:ℝ)/2 ≤ 1 by norm_num)).trans exp_one_lt_three.le
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ x*x^(arity d)/n by positivity),
      (rate_bounds hn hm hl d).1,r]
  have v : 0 < denom d n x := lt_of_lt_of_le zero_lt_one (denom_one ..)
  have id : exp (denom d n x) = exp 1 * (n*log n/x^(arity d)) := by
    rw [denom,max_eq_right (le_of_not_ge a),exp_add,exp_log pow]
  have w : denom d n x * exp (denom d n x/2) ≤ 6*(n*log n/x^(arity d)) := by
    have j := mul_le_mul_of_nonneg_right (add_one_le_exp (denom d n x/2)) (exp_pos (denom d n x/2)).le
    rw [← exp_add,add_halves,id] at j
    linarith only [j,exp_pos (denom d n x/2),mul_le_mul_of_nonneg_right exp_one_lt_three.le pow.le]
  have c : x*x^(arity d)/n * exp (denom d n x/2) ≤ 6*(x*log n/denom d n x) := by
    rw [← mul_div_assoc,le_div_iff₀ v]
    have e : x*x^(arity d)/n * (6*(n*log n/x^(arity d))) = 6*(x*log n) := by field_simp
    linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ x*x^(arity d)/n by positivity),e]
  exact c.trans (mul_le_mul_of_nonneg_left q (by norm_num))

end
end Ulam.Odd.Construction
