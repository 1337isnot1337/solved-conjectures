import Conjectures.FastJLExponential

/-! A single extra random sign symmetrizes the scalar pairing.
The exponential-square moment controls both small and large parameters. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {s : ℝ}

theorem small_cosh (hs : 0 < s) (t x : ℝ) (h : t^2*s ≤ 1) :
    cosh (t*x) ≤ 1-t^2*s+t^2*s*exp (x^2/s) := by
  refine (cosh_le_exp_half_sq _).trans ((exp_le_exp.mpr ?_).trans
    (convex_exp (by positivity : 0 ≤ t^2*s) h (x^2/s)))
  rw [mul_assoc (t^2),mul_div_cancel₀ _ hs.ne',← mul_pow]
  nlinarith [sq_nonneg (t*x)]

theorem big_cosh (hs : 0 < s) (t x : ℝ) :
    cosh (t*x) ≤ exp (t^2*s)*exp (x^2/s) := by
  rw [cosh_eq,← exp_add]
  have hh (z : ℝ) : z*x ≤ z^2*s+x^2/s := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    nlinarith [sq_nonneg (z*s-x),sq_nonneg (z*s),sq_nonneg x]
  have hm := hh (-t)
  rw [neg_sq,neg_mul] at hm
  linarith [exp_le_exp.mpr (hh t),exp_le_exp.mpr hm]

theorem cosh_avg (hs : 0 < s) (t : ℝ) (X : A → ℝ)
    (h : avg (fun a => exp ((X a)^2/s)) ≤ 84) :
    avg (fun a => cosh (t*X a)) ≤ exp (84*(t^2*s)) := by
  have ht : 0 ≤ t^2*s := by positivity
  rcases le_total (t^2*s) 1 with hc|hc
  · refine (avg_mono fun a => small_cosh hs t (X a) hc).trans ?_
    rw [avg_add,avg_const,mul_avg]
    linarith [mul_le_mul_of_nonneg_left h ht,add_one_le_exp (84*(t^2*s))]
  refine (avg_mono fun a => big_cosh hs t (X a)).trans ?_
  rw [mul_avg,show (84:ℝ)*(t^2*s) = t^2*s+83*(t^2*s) by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (h.trans (by linarith [add_one_le_exp (83*(t^2*s))]))
    (exp_pos _).le

theorem signed_cosh (t x : ℝ) :
    avg (fun b => exp (t*(sgn b*x))) = cosh (t*x) := by
  simp [avg,sgn,cosh_eq,div_eq_inv_mul]

end
end FastJL
