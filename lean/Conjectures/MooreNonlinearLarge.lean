import Conjectures.MooreNonlinearPair

/-! Summing the sign products in the logarithm of the discriminant
gives the square of the imbalance. -/

namespace MooreGap.Nonlinear
open Finset Real
open scoped Classical

variable {S : Finset ℝ} {z b x y : ℝ}

theorem Geometry.discr_entry (h : Geometry S z b) (hx : x ∈ S) (hy : y ∈ S) :
    log |x-y| ≤ log (16*b) - (side y*side x)*log z + (if x = y then log z else 0) := by
  have hb := h.hb
  by_cases eq : x = y
  · subst y
    rw [ite_eq_left rfl,side_sq,one_mul,sub_add_cancel,sub_self,abs_zero,log_zero]
    exact log_nonneg (by linarith)
  rw [ite_eq_right eq,add_zero]
  have p := h.pair hx hy (side_abs y)
  rw [← mul_sub,abs_mul,side_abs,one_mul] at p
  exact log_control h.hz (by positivity) (by rw [abs_mul,side_abs,side_abs,one_mul])
    (abs_pos.mpr (sub_ne_zero.mpr eq)) p

theorem Geometry.discr_row (h : Geometry S z b) (hx : x ∈ S) :
    ∑ y ∈ S, log |x-y| ≤ S.card * log (16*b) - imbalance S * side x * log z + log z := by
  apply (sum_le_sum (fun y hy => h.discr_entry hx hy)).trans_eq
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,sum_const,nsmul_eq_mul,imbalance]
  simp [hx]

theorem Geometry.discriminant (h : Geometry S z b) (valid : Factor.Valid S) :
    imbalance S ^ 2 * log z ≤ (S.card:ℝ)^2 * log (16*b) + S.card * log z := by
  have le := (Limit.log_budget valid).trans (sum_le_sum (fun x hx => h.discr_row hx))
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,← sum_mul,← mul_sum,
    nsmul_eq_mul,nsmul_eq_mul] at le
  change 0 ≤ _ - (imbalance S * imbalance S) * _ + _ at le
  linarith only [le]

end MooreGap.Nonlinear
