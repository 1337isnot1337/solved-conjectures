import Conjectures.MooreNonlinearScale

/-! From sign imbalance to a trace bound, retaining a factor of b². -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial

variable {b z : ℝ} {S : Finset ℝ}

theorem Geometry.trace_difference (h : Geometry S z b) :
    |(∑ x ∈ S, x) - imbalance S * (√5*z)| ≤ S.card * (4*b/z) := by
  rw [imbalance,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h.near).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem Geometry.trace_estimate {p : ℤ[X]} (h : Geometry S z b) (hb : 16 ≤ b)
    (hz : log z = b^8) (r : Factor.Record p S) (size : 2 ≤ S.card) :
    |∑ x ∈ S, x| * b^2 ≤ 10*S.card*z := by
  have zp := zero_lt_one.trans_le h.hz
  have cube : b^3 ≤ z^2 := by
    refine (pow_le_pow_right₀ h.hb (by decide : 3 ≤ 8)).trans ?_
    rw [← hz]
    refine (log_le_sub_one_of_pos zp).trans ?_
    nlinarith [h.hz]
  have diff : S.card * (4*b/z) * b^2 ≤ 4*S.card*z := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ zp]
    linarith only [mul_le_mul_of_nonneg_left cube (Nat.cast_nonneg S.card)]
  have main : |imbalance S * (√5*z)| * b^2 ≤ 6*S.card*z := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ √5*z)]
    calc
      _ = (|imbalance S| * b^2)*√5*z := by ring
      _ ≤ (2*S.card)*3*z := mul_le_mul_of_nonneg_right
        (mul_le_mul (h.bound hb hz r size) sqrt_five (by positivity) (by positivity)) zp.le
      _ = _ := by ring
  have tr := abs_add_le ((∑ x ∈ S,x) - imbalance S * (√5*z)) (imbalance S * (√5*z))
  rw [sub_add_cancel] at tr
  linarith only [mul_le_mul_of_nonneg_right tr (sq_nonneg b),
    mul_le_mul_of_nonneg_right h.trace_difference (sq_nonneg b),diff,main]

end MooreGap.Nonlinear
