import Conjectures.DurenTauberianCoefficients.Construction

/-!
# Duren's Tauberian estimate for the coefficients of univalent functions

Let `f(z) = z + a₂z² + ⋯` be univalent in the unit disc, and let `λ ≠ 0` and `δ > 0`. If
`(1-r)² f(r) = λ + O((1-r)^δ)` as `r → 1-`, then `a_n/n = λ + O(n^(-σ))` with `σ = min(δ,1)/2`
(`theorem1`). For every `δ > 0` there is such a function for which `a_n/n - λ` is not
`O(n^(-σ) (log n)^(-3))` (`theorem2`).

* `coef f n` is the Taylor coefficient `f⁽ⁿ⁾(0)/n!`.
* `IsS f` says that `f` is holomorphic and injective in the open unit disc, `f 0 = 0` and
  `f'(0) = 1`.
* `RadialRate f λ δ` is the hypothesis on the radius.

Both theorems are unconditional. Bazilevich's theorem enters with the constant `1` in place of
`1/2`; in this form it is obtained from Milin's inequalities, which the `Grinshpan` modules prove.

Submodules: `Series`, `Milin`, `Growth`, `Energy`, `Exponential`, `Annulus`, `Transform`,
`Average`, `Piece` and `Sharp` prove the first theorem; `Family`, `Waves`, `Example`, `LowerBound`
and `Construction` prove the second one.
-/

namespace DurenTauberianCoefficients
open Filter Asymptotics

/-- **Theorem 1.** A power rate on the radius gives half of the exponent, up to `1/2`, for the
coefficients. -/
theorem theorem1 {f : ℂ → ℂ} {lam : ℂ} {δ : ℝ} (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ)
    (h : RadialRate f lam δ) :
    (fun n : ℕ => coef f n / n - lam) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2)) :=
  coefficient_rate hf hl hδ h

/-- **Theorem 2.** For every `δ > 0` the exponent in Theorem 1 is best possible, up to a factor
`(log n)^3`. -/
theorem theorem2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℂ → ℂ) (lam : ℂ), IsS f ∧ lam ≠ 0 ∧ RadialRate f lam δ ∧
      ¬ (fun n : ℕ => coef f n / n - lam) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2)) * Real.log n ^ (-3 : ℤ) := by
  obtain ⟨f, lam, hf, hl, hr, hn⟩ := exists_slow hδ
  refine ⟨f, lam, hf, hl, hr, fun h => hn (h.congr_right fun n => ?_)⟩
  rw [zpow_neg, div_eq_mul_inv]
  norm_cast

open Metric Set
open scoped Topology

/-- The Koebe function belongs to the class `S`. -/
theorem isS_koebe : IsS koebe where
  hol := koebe_differentiableOn
  inj := by
    intro x hx y hy h
    have hx1 := one_sub_ne_zero hx
    have hy1 := one_sub_ne_zero hy
    have h1 : (x - y) * (1 - x * y) = 0 := by
      rw [koebe, koebe, div_eq_div_iff (pow_ne_zero 2 hx1) (pow_ne_zero 2 hy1)] at h
      linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exfalso
      have h3 : ‖x * y‖ < 1 := by
        rw [norm_mul]
        nlinarith [norm_nonneg x, norm_nonneg y, mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy]
      rw [← sub_eq_zero.1 h2, norm_one] at h3
      exact lt_irrefl _ h3
  zero := by simp [koebe]
  one := by
    rw [(hasDerivAt_koebe (mem_ball_self one_pos)).deriv]
    simp

/-- The Koebe function satisfies the hypothesis with `λ = 1` for `δ ≤ 1`. -/
theorem radialRate_koebe {δ : ℝ} (h1 : δ ≤ 1) : RadialRate koebe 1 δ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have h0 : 0 < 1 - r := by linarith [hr.2]
  have hc : (1 : ℂ) - r ≠ 0 := by exact_mod_cast h0.ne'
  have e : (1 - (r : ℂ)) ^ 2 * koebe r - 1 = -((1 - r : ℝ) : ℂ) := by
    rw [koebe, mul_div_cancel₀ _ (pow_ne_zero 2 hc)]
    push_cast; ring
  rw [e, norm_neg, Complex.norm_real, one_mul, Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
  calc 1 - r = (1 - r) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 - r) ^ δ := Real.rpow_le_rpow_of_exponent_ge h0 (by linarith [hr.1]) h1

/-- For every `δ > 0` one function shows that no exponent above `min δ 1 / 2` is possible in
Theorem 1. -/
theorem exponent_best_possible {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℂ → ℂ) (lam : ℂ), IsS f ∧ lam ≠ 0 ∧ RadialRate f lam δ ∧
      ∀ τ : ℝ, min δ 1 / 2 < τ →
        ¬ (fun n : ℕ => coef f n / n - lam) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-τ) := by
  obtain ⟨f, lam, hf, hl, hr, hn⟩ := theorem2 hδ
  refine ⟨f, lam, hf, hl, hr, fun τ hτ h => hn (h.trans ?_)⟩
  have h1 : (fun x : ℝ => Real.log x ^ (3 : ℝ)) =O[atTop] fun x : ℝ => x ^ (τ - min δ 1 / 2) :=
    (isLittleO_log_rpow_rpow_atTop 3 (by linarith)).isBigO
  have h2 := h1.comp_tendsto tendsto_natCast_atTop_atTop
  have h3 := (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (-τ) * Real.log n ^ (-3 : ℤ)) atTop).mul h2
  refine (h3.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop 1] with n hn1
    have hL : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn1)).ne'
    simp only [Function.comp_apply]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, zpow_neg, mul_assoc]
    norm_cast
    rw [inv_mul_cancel₀ (pow_ne_zero 3 hL), mul_one]
  · filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [Function.comp_apply]
    rw [mul_right_comm, ← Real.rpow_add hn0']
    congr 2; ring

end DurenTauberianCoefficients
