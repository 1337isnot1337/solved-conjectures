import Conjectures.UlamRange
import Conjectures.UlamTwoBudget

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem sparse_mean {x : ℝ} (hn : 16 ≤ n) (hl : 1 ≤ log n) (hx : 1 ≤ x)
    (ha : (a:ℝ) ≤ 4*x) (scale : (m:ℝ) ≤ n*x^2) :
    3*(3*(a:ℝ))^2 * (2*m/((n-1).choose 2:ℝ)) * exp (denom n x/2) ≤ 50000*twoRate n x := by
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have z : 0 < (n:ℝ) := by linarith
  have px : 0 < x := by linarith
  have h : (0:ℝ) < (n-1).choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ n-1 by omega)
  have l := pairs_size (n := n) (by omega)
  have a1 : 3*(3*(a:ℝ))^2 ≤ 432*x^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg a) ha 2]
  have a2 : 2*m/((n-1).choose 2:ℝ) ≤ 16*x^2/n := by
    rw [div_le_div_iff₀ h z]
    linarith only [mul_le_mul_of_nonneg_right scale z.le,mul_le_mul_of_nonneg_right l (sq_nonneg x)]
  have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right a3 (exp_pos _).le).trans ?_
  rw [show 432*x^2*(16*x^2/(n:ℝ)) = 6912*(x^4/n) by ring]
  linarith only [rate_exp p hl hx,(rate_bounds hl px.le).1]

theorem sparse_space {x : ℝ} (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (hx : 1 ≤ x)
    (ha : (a:ℝ) ≤ 4*x) (ceil : 50000*twoRate n x ≤ (u:ℝ)) :
    (n:ℝ)^(3*a) < exp (u*(denom n x/2)) := by
  have p : (0:ℝ) < n := by linarith
  have px : 0 < x := by linarith
  have h : 0 < denom n x := by linarith only [denom_one n x]
  have q := (div_le_iff₀ h).mp (rate_bounds hl px.le).2.2
  have l : 0 < log n := by linarith
  rw [← exp_log p,← exp_nat_mul,exp_lt_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha l.le, q,
    mul_le_mul_of_nonneg_right ceil h.le,show 0 < x*log n by positivity]

end Examples
end
end Ulam
