import Conjectures.CageLogRoots

/-! The first 128 terms suffice uniformly on the circle of radius 31/32. -/
namespace MooreGap.Cage.Log
open Finset Roots
noncomputable section

theorem taylor_term (w : ℂ) (j : ℕ) :
    (-1:ℂ)^(j+1) * (-w)^j / j = -(w^j / j) := by
  rw [pow_succ, mul_right_comm, ← mul_pow]
  simp [neg_div]

theorem series_eq {x : ℝ} {u : ℂ} (hx : u.re = x/2) (eq : u^2 = x*u-1) :
    series (evenAt x) = -2 * (Complex.logTaylor (128+1) (-((b:ℂ)*u^2))).re := by
  rw [Complex.logTaylor,sum_range_succ',taylor_term _ 0,Nat.cast_zero,div_zero,
    neg_zero,add_zero,Complex.re_sum,mul_sum,series]
  refine sum_congr rfl fun j _ => ?_
  rw [taylor_term,Complex.neg_re,Complex.div_natCast_re,mul_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,even_diff hx eq,Nat.cast_add,Nat.cast_one]
  ring

theorem taylor_error {w : ℂ} (h : ‖w‖ = b) :
    -2 * Real.log ‖1 - w‖ ≤
      -2 * (Complex.logTaylor (128+1) (-w)).re + 1/50 := by
  have hw : ‖-w‖ < 1 := by rw [norm_neg,h,b]; norm_num
  have he := (Complex.abs_re_le_norm _).trans (Complex.norm_log_sub_logTaylor_le 128 hw)
  rw [Complex.sub_re,Complex.log_re,← sub_eq_add_neg,norm_neg,h] at he
  have hu : b ^ (128+1) * (1-b)⁻¹ / ((128:ℝ)+1) ≤ 1/100 := by
    norm_num [b]
  linarith [(abs_le.mp (he.trans hu)).1]

theorem approx {x : ℝ} (h : |x| ≤ 2) :
    -Real.log (factor x) ≤ series (evenAt x) + 1/50 := by
  obtain ⟨u,hu,hx,eq⟩ := on_circle h
  have hw : ‖(b:ℂ)*u^2‖ = b := by
    rw [norm_mul,Complex.norm_of_nonneg (show 0 ≤ b by unfold b; norm_num),norm_pow,hu]
    ring
  rw [factor_eq hu hx eq, Real.log_pow, series_eq hx eq]
  push_cast
  linarith [taylor_error hw]

end
end MooreGap.Cage.Log
