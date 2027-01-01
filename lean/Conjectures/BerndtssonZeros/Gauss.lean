import Conjectures.BerndtssonZeros.Series

/-!
# The Gaussian integrals in the counterexample
-/

open MeasureTheory Set Filter Topology

namespace BerndtssonZeros

/-- The integrand after completion of the square. -/
noncomputable def gi (x : ℝ) (z v : ℂ) (θ : ℝ) : ℂ :=
  ((Real.cos (x * θ) : ℝ) : ℂ) * Complex.exp (-z * (θ - v) ^ 2)

lemma continuous_gi (x : ℝ) (z v : ℂ) : Continuous (gi x z v) := by
  unfold gi; fun_prop

/-- The size condition on `z = s + iy` and on `Im v`. -/
structure Near (z v : ℂ) : Prop where
  pos : 0 < z.re
  im : |z.im| ≤ z.re
  small : 3 * z.re * v.im ^ 2 ≤ 1

lemma norm_gi_le {x : ℝ} {z v : ℂ} (h : Near z v) (θ : ℝ) :
    ‖gi x z v θ‖ ≤ Real.exp 1 * Real.exp (-(z.re / 2) * (θ - v.re) ^ 2) := by
  rw [gi, norm_mul, Complex.norm_real, Complex.norm_exp, ← Real.exp_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (Real.exp_le_exp.2 ?_)
  have e : (-z * ((θ : ℂ) - v) ^ 2).re =
      -z.re * ((θ - v.re) ^ 2 - v.im ^ 2) - 2 * z.im * (θ - v.re) * v.im := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
  rw [e]
  have h1 : -(2 * z.im * (θ - v.re) * v.im) ≤ z.re * (2 * |θ - v.re| * |v.im|) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_right h.im (by positivity : 0 ≤ 2 * |θ - v.re| * |v.im|)
    nlinarith
  have h2 : 2 * |θ - v.re| * |v.im| ≤ (θ - v.re) ^ 2 / 2 + 2 * v.im ^ 2 := by
    rw [← sq_abs (θ - v.re), ← sq_abs v.im]
    nlinarith [sq_nonneg (|θ - v.re| - 2 * |v.im|)]
  have h3 := mul_le_mul_of_nonneg_left h2 h.pos.le
  have := h.small
  nlinarith

lemma int_gauss {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun θ : ℝ => Real.exp (-b * (θ - a) ^ 2)) ∧
      ∫ θ : ℝ, Real.exp (-b * (θ - a) ^ 2) = √(Real.pi / b) := by
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (fun θ => Real.exp (-b * θ ^ 2)) a, integral_gaussian]

lemma integrable_gi {x : ℝ} {z v : ℂ} (h : Near z v) : Integrable (gi x z v) :=
  ((int_gauss (half_pos h.pos) v.re).1.const_mul (Real.exp 1)).mono'
    (continuous_gi x z v).aestronglyMeasurable (Eventually.of_forall (norm_gi_le h))

/-- The normalising factor `√(z/π)`. -/
noncomputable def nf (z : ℂ) : ℂ := ((Real.pi / z) ^ (1 / 2 : ℂ))⁻¹

lemma nf_ne {z : ℂ} (h : 0 < z.re) : nf z ≠ 0 := by
  have hz : z ≠ 0 := fun h' => by simp [h'] at h
  refine inv_ne_zero ?_
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz)]
  exact Complex.exp_ne_zero _

lemma norm_nf {z : ℂ} (h : 0 < z.re) (hi : |z.im| ≤ z.re) : ‖nf z‖ ≤ √(2 * z.re / Real.pi) := by
  have hz : z ≠ 0 := fun h' => by simp [h'] at h
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw : ((Real.pi : ℂ) / z) ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz
  have e : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [nf, norm_inv, e, Complex.norm_cpow_real, norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  refine Real.sqrt_le_sqrt ?_
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos h] at this
  have := Real.pi_pos
  gcongr; linarith

/-- The full integral. -/
lemma nf_integral {z : ℂ} (h : 0 < z.re) (x : ℝ) (v : ℂ) :
    nf z * ∫ θ : ℝ, gi x z v θ = Complex.exp (-(x ^ 2 / (4 * z))) * Complex.cos (x * v) := by
  have hz : z ≠ 0 := fun h' => by simp [h'] at h
  have hb : (-z).re < 0 := by simpa using h
  have e : ∀ θ : ℝ, gi x z v θ =
      (1 / 2) * (Complex.exp (-z * θ ^ 2 + (2 * z * v + x * Complex.I) * θ + -z * v ^ 2) +
        Complex.exp (-z * θ ^ 2 + (2 * z * v - x * Complex.I) * θ + -z * v ^ 2)) := fun θ => by
    have a1 : Complex.exp (-z * θ ^ 2 + (2 * z * v + x * Complex.I) * θ + -z * v ^ 2) =
        Complex.exp ((x * θ : ℝ) * Complex.I) * Complex.exp (-z * (θ - v) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have a2 : Complex.exp (-z * θ ^ 2 + (2 * z * v - x * Complex.I) * θ + -z * v ^ 2) =
        Complex.exp (-(x * θ : ℝ) * Complex.I) * Complex.exp (-z * (θ - v) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [gi, Complex.ofReal_cos, Complex.cos, a1, a2]; ring
  have b1 : Complex.exp (-z * v ^ 2 - (2 * z * v + x * Complex.I) ^ 2 / (4 * -z)) =
      Complex.exp (-(x ^ 2 / (4 * z))) * Complex.exp (x * v * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have b2 : Complex.exp (-z * v ^ 2 - (2 * z * v - x * Complex.I) ^ 2 / (4 * -z)) =
      Complex.exp (-(x ^ 2 / (4 * z))) * Complex.exp (-(x * v) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add (integrable_cexp_quadratic' hb _ _)
    (integrable_cexp_quadratic' hb _ _), integral_cexp_quadratic hb, integral_cexp_quadratic hb,
    neg_neg, b1, b2, Complex.cos]
  have h1 : nf z * ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) = 1 :=
    inv_mul_cancel₀ fun h' => nf_ne h (by rw [nf, h', inv_zero])
  linear_combination (1 / 2) * Complex.exp (-(x ^ 2 / (4 * z))) *
    (Complex.exp (x * v * Complex.I) + Complex.exp (-(x * v) * Complex.I)) * h1

lemma three_bound {s : ℝ} (hs : 0 < s) : √(2 * s / Real.pi) * √(Real.pi / (s / 2)) ≤ 2 ∧
    √(2 * s / Real.pi) * √(Real.pi / (s / 4)) ≤ 3 := by
  have := Real.pi_pos
  constructor
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, le_of_eq ?_⟩
    field_simp
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [show 2 * s / Real.pi * (Real.pi / (s / 4)) = 8 by field_simp; norm_num]; norm_num

lemma exp_one_le : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- Any partial integral is bounded. -/
lemma part_bound {z v : ℂ} (h : Near z v) (x a b : ℝ) (hab : a ≤ b) :
    ‖nf z * ∫ θ in a..b, gi x z v θ‖ ≤ 9 := by
  obtain ⟨i1, i2⟩ := int_gauss (half_pos h.pos) v.re
  have h1 : ‖∫ θ in a..b, gi x z v θ‖ ≤ Real.exp 1 * √(Real.pi / (z.re / 2)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine (norm_integral_le_of_norm_le (i1.const_mul (Real.exp 1)).integrableOn
      (Eventually.of_forall (norm_gi_le h))).trans ?_
    rw [← i2, ← integral_const_mul]
    exact setIntegral_le_integral (i1.const_mul _) (Eventually.of_forall fun _ => by positivity)
  rw [norm_mul]
  have h2 := norm_nf h.pos h.im
  have h3 := (three_bound h.pos).1
  have h4 := exp_one_le
  calc _ ≤ √(2 * z.re / Real.pi) * (Real.exp 1 * √(Real.pi / (z.re / 2))) := by gcongr
    _ = Real.exp 1 * (√(2 * z.re / Real.pi) * √(Real.pi / (z.re / 2))) := by ring
    _ ≤ 3 * 2 := by gcongr
    _ ≤ 9 := by norm_num

/-- The tail of the integral is small. -/
lemma tail_bound {z v : ℂ} (h : Near z v) (x a b η : ℝ) (hη : 0 ≤ η) (ha : a ≤ v.re - 2 * η)
    (hb : v.re + 2 * η ≤ b) :
    ‖nf z * (∫ θ in a..b, gi x z v θ) - nf z * ∫ θ, gi x z v θ‖ ≤
      9 * Real.exp (-(z.re * η ^ 2)) := by
  obtain ⟨i1, i2⟩ := int_gauss (by linarith [h.pos] : 0 < z.re / 4) v.re
  have hg := integrable_gi (x := x) h
  have e : (∫ θ in a..b, gi x z v θ) - ∫ θ, gi x z v θ = -∫ θ in (Ioc a b)ᶜ, gi x z v θ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hg]
    ring
  have h1 : ‖∫ θ in (Ioc a b)ᶜ, gi x z v θ‖ ≤
      Real.exp 1 * Real.exp (-(z.re * η ^ 2)) * √(Real.pi / (z.re / 4)) := by
    refine (norm_integral_le_of_norm_le
      (i1.const_mul (Real.exp 1 * Real.exp (-(z.re * η ^ 2)))).integrableOn
      ((ae_restrict_mem measurableSet_Ioc.compl).mono fun θ hθ => ?_)).trans ?_
    · refine (norm_gi_le h θ).trans ?_
      rw [mul_assoc, ← Real.exp_add (-(z.re * η ^ 2))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      have : (2 * η) ^ 2 ≤ (θ - v.re) ^ 2 := by
        rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hθ
        rcases hθ with h' | h' <;> nlinarith
      nlinarith [h.pos]
    · rw [← i2, ← integral_const_mul]
      exact setIntegral_le_integral (i1.const_mul _) (Eventually.of_forall fun _ => by positivity)
  rw [← mul_sub, e, norm_mul, norm_neg]
  have h2 := norm_nf h.pos h.im
  have h3 := (three_bound h.pos).2
  have h4 := exp_one_le
  calc _ ≤ √(2 * z.re / Real.pi) *
        (Real.exp 1 * Real.exp (-(z.re * η ^ 2)) * √(Real.pi / (z.re / 4))) := by gcongr
    _ = Real.exp 1 * (√(2 * z.re / Real.pi) * √(Real.pi / (z.re / 4))) *
        Real.exp (-(z.re * η ^ 2)) := by ring
    _ ≤ 3 * 3 * Real.exp (-(z.re * η ^ 2)) := by gcongr
    _ = _ := by norm_num

end BerndtssonZeros
