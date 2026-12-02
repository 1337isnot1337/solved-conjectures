import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Polynomial.Fourier

open Finset Polynomial

namespace NemethSeberryShu

private theorem norm_one_add_sq (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  ring

/-- AM–GM applied to the squared factors of a centered product polynomial. -/
theorem centered_product_norm_sq_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (hx : ∑ i, x i = 0) (u : ℂ) :
    ‖∏ i, (1 + u * x i)‖ ^ 2 ≤ (1 + ‖u‖ ^ 2 * (∑ i, ‖x i‖ ^ 2) / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlin : ∑ i : Fin n, (u * x i).re = 0 := by
    have h := congrArg Complex.re (show ∑ i : Fin n, u * x i = 0 by rw [← mul_sum, hx, mul_zero])
    simpa [Complex.re_sum] using h
  have hsum :
      (∑ i : Fin n, ‖1 + u * x i‖ ^ 2) = (n : ℝ) + ‖u‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
    simp_rw [norm_one_add_sq, sum_add_distrib, ← mul_sum, hlin, mul_zero, add_zero,
      norm_mul, mul_pow, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ => 1)
    (fun i => ‖1 + u * x i‖ ^ 2) (by intros; norm_num) (by simpa using hn')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsum] at hmean
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => sq_nonneg _) _) hmean n
  rw [← Real.rpow_mul_natCast (prod_nonneg fun i _ => sq_nonneg _),
    inv_mul_cancel₀ hn'.ne', Real.rpow_one] at hpow
  rw [norm_prod, ← prod_pow]
  simpa [add_div, hn'.ne'] using hpow

/-- Each coefficient of the scaled product is bounded by its circle mean.
The bound applies to either of the centered Fourier Gaussian vectors. -/
theorem centered_product_coeff_norm_sq_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (hx : ∑ i, x i = 0) (r : ℝ) (m : ℕ) :
    ‖(∏ i, (1 + C ((r : ℂ) * x i) * X)).coeff m‖ ^ 2 ≤
      (1 + r ^ 2 * (∑ i, ‖x i‖ ^ 2) / n) ^ n := by
  let f : ℂ[X] := ∏ i, (1 + C ((r : ℂ) * x i) * X)
  have hcoeff : ‖f.coeff m‖ ^ 2 ≤ ∑ i ∈ f.support, ‖f.coeff i‖ ^ 2 := by
    by_cases hm : m ∈ f.support
    · exact single_le_sum (f := fun i => ‖f.coeff i‖ ^ 2) (fun _ _ => sq_nonneg _) hm
    · simp only [notMem_support_iff.mp hm, norm_zero, zero_pow two_ne_zero]
      exact sum_nonneg (fun _ _ => sq_nonneg _)
  refine hcoeff.trans ?_
  rw [f.sum_sq_norm_coeff_eq_circleAverage]
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (f.continuous.norm.pow 2).continuousOn.circleIntegrable'
  · intro u hu
    have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have heval : f.eval u = ∏ i, (1 + (u * (r : ℂ)) * x i) := by
      simp [f, Polynomial.eval_prod, mul_comm, mul_left_comm]
    rw [heval]
    have h := centered_product_norm_sq_le hn x hx (u * (r : ℂ))
    simpa [norm_mul, hu', Complex.norm_real, sq_abs] using h

end NemethSeberryShu
