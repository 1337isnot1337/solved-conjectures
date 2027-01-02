import Conjectures.BbkNonnegativeNumerators.Criterion
import Conjectures.BBKQProductMonotonicity.FactorSums
import Conjectures.LineSizeCoefficientIntegralSeries

/-!
# The coefficients as integrals

`y a b m` is the coefficient of `q ^ m` in `(1 - q³) P a b`. With `q = e^(-u)` this product is
`F A B 0 u e^(-A B u)`, where `A = a - 1`, `B = b - 1` and `F A B t u` is
`e^(-t u) ∏ sinh ((z i + B) u) / sinh (z i u)`.
-/

namespace BBKQProductMonotonicity

open PowerSeries Finset BbkNonnegativeNumerators
open LineSize.Generating (HasSeriesValue hasSeriesValue_X_pow hasSeriesValue_one geometric
  hasSeriesValue_geometric geometric_mul_one_sub seriesTerm)
open LineSize.CoefficientIntegral (circlePoint fourierKernel powerSeries_integral
  powerSeriesValue_eq norm_circlePoint)

/-- The integrand of the coefficient integral. -/
noncomputable def F (A B : ℕ) (t : ℝ) (u : ℂ) : ℂ :=
  (∏ i ∈ range A, Complex.sinh ((zz i + B : ℝ) * u) / Complex.sinh ((zz i : ℝ) * u)) *
    Complex.exp (-(t * u))

theorem map_geom {w : ℕ} (hw : 0 < w) : (geom w).map (Int.castRingHom ℚ) = geometric w := by
  have h1 : (1 - X ^ w : ℚ⟦X⟧) * (geom w).map (Int.castRingHom ℚ) = 1 := by
    have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (one_sub_mul_geom hw.ne')
    simpa using this
  have h2 : (1 - X ^ w : ℚ⟦X⟧) * geometric w = 1 := by
    rw [mul_comm, geometric_mul_one_sub w hw]
  have h3 : (1 - X ^ w : ℚ⟦X⟧) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_left_cancel₀ h3 (h1.trans h2.symm)

theorem one_sub_mul_P (A B : ℕ) : (1 - X ^ 3) * P (A + 1) (B + 1) =
    ∏ i ∈ range A, ((1 - X ^ (2 * B + 5 + 2 * i)) * geom (2 * i + 5)) := by
  have h1 : ∏ j ∈ Ico 1 (A + 1), (1 - X ^ (2 * (B + 1) + 1 + 2 * j) : ℤ⟦X⟧) =
      ∏ i ∈ range A, (1 - X ^ (2 * B + 5 + 2 * i)) := by
    rw [prod_Ico_eq_prod_range]
    refine prod_congr (by simp) fun i _ => ?_
    congr 2; ring
  have h2 : ∏ j ∈ Icc 1 (A + 1), geom (2 * j + 1) = geom 3 * ∏ i ∈ range A, geom (2 * i + 5) := by
    have : Icc 1 (A + 1) = Ico 1 (A + 2) := by ext; simp; omega
    rw [this, prod_Ico_eq_prod_range, show A + 2 - 1 = A + 1 by omega, prod_range_succ', mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    congr 1; ring
  rw [P, h1, h2, prod_mul_distrib, mul_left_comm, ← mul_assoc (1 - X ^ 3),
    one_sub_mul_geom (by norm_num), one_mul]

theorem hasValue_neg {f : ℚ⟦X⟧} {z v : ℂ} (h : HasSeriesValue f z v) : HasSeriesValue (-f) z (-v) := by
  have e : ∀ n, seriesTerm (-f) z n = -seriesTerm f z n := fun n => by simp [seriesTerm]
  exact ⟨h.summable_norm.congr fun n => by rw [e, norm_neg], h.hasSum.neg.congr_fun e⟩

theorem hasValue_one_sub {w : ℕ} (z : ℂ) :
    HasSeriesValue ((1 - X ^ w : ℤ⟦X⟧).map (Int.castRingHom ℚ)) z (1 - z ^ w) := by
  have := (hasSeriesValue_one z).add (hasValue_neg (hasSeriesValue_X_pow z w))
  simpa [sub_eq_add_neg] using this

theorem hasValue_prod (A B : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSeriesValue (((1 - X ^ 3) * P (A + 1) (B + 1)).map (Int.castRingHom ℚ)) z
      (∏ i ∈ range A, (1 - z ^ (2 * B + 5 + 2 * i)) * (1 - z ^ (2 * i + 5))⁻¹) := by
  rw [one_sub_mul_P, map_prod]
  induction A with
  | zero => simpa using hasSeriesValue_one z
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, map_mul, map_geom (by omega)]
    exact ih.mul ((hasValue_one_sub z).mul (hasSeriesValue_geometric _ (by omega) z hz))

theorem factor_eq (B i : ℕ) (u : ℂ) :
    (1 - Complex.exp (-u) ^ (2 * B + 5 + 2 * i)) * (1 - Complex.exp (-u) ^ (2 * i + 5))⁻¹ =
      Complex.sinh ((zz i + B : ℝ) * u) / Complex.sinh ((zz i : ℝ) * u) * Complex.exp (-(B * u)) := by
  have key : ∀ (r : ℝ) (w : ℕ), (w : ℂ) = 2 * r → 1 - Complex.exp (-u) ^ w =
      2 * Complex.exp (-(r * u)) * Complex.sinh (r * u) := by
    intro r w hw
    rw [← Complex.exp_nat_mul, hw, Complex.sinh]
    have e1 : Complex.exp (2 * (r : ℂ) * -u) = Complex.exp (-(r * u)) * Complex.exp (-(r * u)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (-(r * u)) * Complex.exp (r * u) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e1]
    linear_combination -e2
  have h1 := key (zz i + B) (2 * B + 5 + 2 * i) (by rw [zz]; push_cast; ring)
  have h2 := key (zz i) (2 * i + 5) (by rw [zz]; push_cast; ring)
  have h3 : Complex.exp (-(((zz i + B : ℝ) : ℂ) * u)) =
      Complex.exp (-((zz i : ℝ) * u)) * Complex.exp (-(B * u)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, h3, mul_inv, mul_inv]
  have h4 := Complex.exp_ne_zero (-((zz i : ℝ) * u))
  field_simp

/-- The generating function at `q = e^(-u)`. -/
theorem value_eq (A B : ℕ) (u : ℂ) :
    ∏ i ∈ range A, (1 - Complex.exp (-u) ^ (2 * B + 5 + 2 * i)) *
      (1 - Complex.exp (-u) ^ (2 * i + 5))⁻¹ = F A B (A * B) u := by
  rw [F, prod_congr rfl fun i _ => factor_eq B i u, prod_mul_distrib, prod_const, card_range,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

theorem F_conj (A B : ℕ) (t : ℝ) (u : ℂ) :
    F A B t (starRingEnd ℂ u) = starRingEnd ℂ (F A B t u) := by
  simp only [F, map_mul, map_prod, map_div₀, ← Complex.sinh_conj, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal]

theorem continuous_F (A B : ℕ) (t : ℝ) {σ : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, Complex.sinh (r * (σ + θ * Complex.I)) ≠ 0) :
    Continuous fun θ : ℝ => F A B t (σ + θ * Complex.I) := by
  unfold F
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) (by fun_prop)
  exact Continuous.div (by fun_prop) (by fun_prop) fun θ => h _ (zz_pos i) θ

/-- **The coefficient integral** on the line `Re u = s`. -/
theorem y_eq_integral (A B m : ℕ) {t : ℕ} (hm : m + t = A * B) {s : ℝ} (hs : 0 < s)
    (h : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, Complex.sinh (r * (s + θ * Complex.I)) ≠ 0) :
    (y (A + 1) (B + 1) m : ℝ) * Real.pi =
      ∫ θ in (0 : ℝ)..Real.pi, (F A B t (s + θ * Complex.I)).re := by
  have hq0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hval := fun {z : ℂ} (hz : ‖z‖ < 1) => hasValue_prod A B hz
  have h1 := powerSeries_integral hq0 (hval (z := (Real.exp (-s) : ℝ)) (by
    rwa [Complex.norm_of_nonneg hq0])) m
  have h2 : ∀ θ : ℝ, LineSize.CoefficientIntegral.powerSeriesValue
      (((1 - X ^ 3) * P (A + 1) (B + 1)).map (Int.castRingHom ℚ)) (circlePoint (Real.exp (-s)) θ) *
      fourierKernel m θ = starRingEnd ℂ (F A B t (s + θ * Complex.I)) * (Real.exp (-(s * m)) : ℝ) := by
    intro θ
    rw [powerSeriesValue_eq (hval (by rwa [norm_circlePoint hq0]))]
    have e : circlePoint (Real.exp (-s)) θ = Complex.exp (-(s - θ * Complex.I)) := by
      rw [circlePoint, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have hc : starRingEnd ℂ (s + θ * Complex.I) = s - θ * Complex.I := by
      simp [sub_eq_add_neg]
    rw [e, value_eq A B, ← F_conj, hc, F, F, mul_assoc, mul_assoc]
    congr 1
    rw [fourierKernel, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have : ((A : ℂ) * B) = m + t := by exact_mod_cast hm.symm
    push_cast
    rw [this]; ring
  simp_rw [h2] at h1
  rw [intervalIntegral.integral_mul_const] at h1
  have hcont := continuous_F A B t h
  have h3 : (Real.exp (-s) : ℂ) ^ m = (Real.exp (-(s * m)) : ℝ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h4 : ((Real.exp (-(s * m)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [h3, ← mul_assoc] at h1
  have h5 := congrArg Complex.reCLM (mul_right_cancel₀ h4 h1)
  have h8 : Continuous fun θ : ℝ => starRingEnd ℂ (F A B t (s + θ * Complex.I)) :=
    Complex.continuous_conj.comp hcont
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h8.intervalIntegrable _ _)] at h5
  simp only [Complex.reCLM_apply, Complex.conj_re] at h5
  set g : ℝ → ℝ := fun θ => (F A B t (s + θ * Complex.I)).re with hg
  have hgc : Continuous g := Complex.continuous_re.comp hcont
  have hev : ∀ θ, g (-θ) = g θ := fun θ => by
    have hc : (s + (-θ : ℝ) * Complex.I : ℂ) = starRingEnd ℂ (s + θ * Complex.I) := by
      simp
    simp only [hg]
    rw [hc, F_conj, Complex.conj_re]
  have h6 : ∫ θ in (-Real.pi)..0, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun θ _ => hev θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ 0)
    (hgc.intervalIntegrable _ _), h6] at h5
  have h7 : ((2 * (Real.pi : ℂ)) * Rat.castHom ℂ (coeff m (((1 - X ^ 3) *
      P (A + 1) (B + 1)).map (Int.castRingHom ℚ)))).re = 2 * Real.pi * y (A + 1) (B + 1) m := by
    rw [coeff_map, ← y]
    have : (2 * (Real.pi : ℂ)) * Rat.castHom ℂ (Int.castRingHom ℚ (y (A + 1) (B + 1) m)) =
        ((2 * Real.pi * y (A + 1) (B + 1) m : ℝ) : ℂ) := by
      push_cast; simp
    rw [this, Complex.ofReal_re]
  rw [h7] at h5
  linarith

end BBKQProductMonotonicity
