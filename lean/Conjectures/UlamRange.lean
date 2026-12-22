import Conjectures.UlamRegime
import Conjectures.UlamChoose

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

variable {t x : ℝ}

theorem rate_bounds (hl : 1 ≤ log n) (ht : 0 ≤ t) :
    1 ≤ twoRate n t ∧ t^4/n ≤ twoRate n t ∧ t*log n/denom n t ≤ twoRate n t := by
  have h : 0 < log n := by linarith
  have d : 0 < denom n t := by linarith only [denom_one n t]
  have p : 0 ≤ t^4/n := by positivity
  have q : 0 ≤ t*log n/denom n t := by positivity
  unfold twoRate
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rate_max (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (ht : 0 ≤ t) :
    twoRate n (max 1 t) ≤ 3 * twoRate n t := by
  have b := (rate_bounds hl ht).1
  rcases le_total 1 t with h|h
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left h]
  have k : log n ≤ denom n 1 := by
    unfold denom
    rw [one_pow,div_one]
    have v := log_le_log (show (0:ℝ) < n by linarith)
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hl)
    linarith only [v,le_max_right (0:ℝ) (log (n*log n))]
  have pn : 0 < denom n 1 := by linarith
  have l := (div_le_one pn).mpr k
  have u := (div_le_one (by linarith : (0:ℝ)<n)).mpr hn.le
  rw [twoRate,one_pow,one_mul]
  linarith only [l,u,b]

theorem rate_exp (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (hx : 1 ≤ x) :
    x^4/n * exp (denom n x / 2) ≤ 6*twoRate n x := by
  have p : 0 < x := by linarith
  have l : 0 < log n := by linarith
  have pos : 0 < (n:ℝ) := by linarith
  have pow : 0 < (n:ℝ)*log n/x^3 := by positivity
  obtain ⟨h,r,q⟩ := rate_bounds hl p.le
  by_cases a : log (n*log n/x^3) ≤ 0
  · have s : denom n x = 1 := by simp only [denom,max_eq_left a,add_zero]
    rw [s]
    have e := (exp_le_exp.mpr (show (1:ℝ)/2 ≤ 1 by norm_num)).trans exp_one_lt_three.le
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ x^4/n by positivity),h,r]
  have d : 0 < denom n x := by linarith only [denom_one n x]
  have id : exp (denom n x) = exp 1 * (n*log n/x^3) := by
    rw [denom,max_eq_right (le_of_not_ge a),exp_add,exp_log pow]
  have v : denom n x * exp (denom n x/2) ≤ 6*(n*log n/x^3) := by
    have j := mul_le_mul_of_nonneg_right (add_one_le_exp (denom n x/2)) (exp_pos (denom n x/2)).le
    rw [← exp_add,add_halves,id] at j
    linarith only [j,exp_pos (denom n x/2),mul_le_mul_of_nonneg_right exp_one_lt_three.le pow.le]
  have c : x^4/n * exp (denom n x/2) ≤ 6*(x*log n/denom n x) := by
    rw [← mul_div_assoc,le_div_iff₀ d]
    have e : x^4/n * (6*(n*log n/x^3)) = 6*(x*log n) := by field_simp
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ x^4/n by positivity),e]
  exact c.trans (mul_le_mul_of_nonneg_left q (by norm_num))

end Examples
end
end Ulam
