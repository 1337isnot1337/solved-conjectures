import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Jensen's inequality in a half-plane

For a complex polynomial `P` and `y ≠ 0`, the value `log ‖P (x + i y)‖` is at most the Poisson
integral of `log ‖P‖` over the real line (`log_norm_eval_le_poisson`). The proof transfers Jensen's
formula from the unit disc by a Cayley transform. The substitution on the boundary is
`τ = tan (θ / 2)`.
-/

open Complex MeasureTheory Set Filter Topology Polynomial Real

namespace KrooLAlphaSpheres

/-! ## The substitution `τ = tan (θ / 2)` -/

lemma cos_half_pos {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

lemma injOn_tan_half : InjOn (fun θ : ℝ ↦ Real.tan (θ / 2)) (Ioo (-π) π) := fun a ha b hb h ↦ by
  have := Real.injOn_tan (x₁ := a / 2) (x₂ := b / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ h
  linarith

lemma image_tan_half : (fun θ : ℝ ↦ Real.tan (θ / 2)) '' Ioo (-π) π = univ := by
  refine eq_univ_of_forall fun τ ↦ ⟨2 * Real.arctan τ, ⟨?_, ?_⟩, ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan τ]
  · linarith [Real.arctan_lt_pi_div_two τ]
  · change Real.tan (2 * Real.arctan τ / 2) = τ
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]

lemma hasDerivAt_tan_half {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    HasDerivAt (fun θ : ℝ ↦ Real.tan (θ / 2)) ((1 + Real.tan (θ / 2) ^ 2) / 2) θ := by
  have h1 := (cos_half_pos hθ).ne'
  have h2 := (Real.hasDerivAt_tan h1).comp θ ((hasDerivAt_id θ).div_const 2)
  refine h2.congr_deriv ?_
  rw [← Real.inv_one_add_tan_sq h1]
  simp [div_eq_mul_inv]

lemma deriv_mul_kernel (G : ℝ → ℝ) (θ : ℝ) :
    |(1 + Real.tan (θ / 2) ^ 2) / 2| • (G (Real.tan (θ / 2)) * (1 + Real.tan (θ / 2) ^ 2)⁻¹) =
      G (Real.tan (θ / 2)) / 2 := by
  have : 0 < 1 + Real.tan (θ / 2) ^ 2 := by positivity
  rw [abs_of_pos (by positivity), smul_eq_mul]
  field_simp

lemma integrable_kernel_iff (G : ℝ → ℝ) :
    Integrable (fun τ : ℝ ↦ G τ * (1 + τ ^ 2)⁻¹) ↔
      IntegrableOn (fun θ : ℝ ↦ G (Real.tan (θ / 2)) / 2) (Ioo (-π) π) := by
  rw [← integrableOn_univ, ← image_tan_half,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ ↦ (hasDerivAt_tan_half hθ).hasDerivWithinAt) injOn_tan_half]
  simp only [deriv_mul_kernel]

lemma integral_kernel (G : ℝ → ℝ) :
    ∫ τ : ℝ, G τ * (1 + τ ^ 2)⁻¹ = ∫ θ in Ioo (-π) π, G (Real.tan (θ / 2)) / 2 := by
  rw [← setIntegral_univ, ← image_tan_half,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ ↦ (hasDerivAt_tan_half hθ).hasDerivWithinAt) injOn_tan_half]
  simp only [deriv_mul_kernel]

/-! ## Jensen's inequality on the disc -/

lemma log_norm_le_circleAverage {H : ℂ → ℂ} (hH : Differentiable ℂ H) (h0 : H 0 ≠ 0) :
    Real.log ‖H 0‖ ≤ circleAverage (fun w ↦ Real.log ‖H w‖) 0 1 := by
  have h1 : AnalyticOnNhd ℂ H (Metric.closedBall 0 |1|) := fun z _ ↦ hH.analyticAt z
  rw [h1.circleAverage_log_norm one_ne_zero h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
  · refine mul_nonneg ?_ ?_
    · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg h1 u
    · rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply Real.log_nonneg
        rw [one_mul, zero_sub, norm_neg]
        exact (one_le_inv₀ (norm_pos_iff.2 hu0)).2 (by simpa using hu)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    simp

lemma periodic_circle (f : ℂ → ℝ) :
    Function.Periodic (fun θ : ℝ ↦ f (circleMap 0 1 θ)) (2 * π) := fun θ ↦ by
  change f (circleMap 0 1 (θ + 2 * π)) = _
  rw [periodic_circleMap 0 1 θ]

lemma circleAverage_eq_Ioo (f : ℂ → ℝ) :
    circleAverage f 0 1 = (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, f (circleMap 0 1 θ) := by
  have h1 := (periodic_circle f).intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h1
  rw [circleAverage_def, h1, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo, smul_eq_mul]

lemma integrableOn_Ioo_of_circleIntegrable {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) :
    IntegrableOn (fun θ ↦ f (circleMap 0 1 θ)) (Ioo (-π) π) := by
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ f (circleMap 0 1 θ)) volume (-π) π :=
    (periodic_circle f).intervalIntegrable (t := 0) (by positivity)
      (by rw [zero_add]; exact hf) _ _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])] at h1
  exact h1

/-! ## The Cayley transform of a polynomial -/

/-- The polynomial `(1 + w) ^ N * P (x + i y (1 - w) / (1 + w))`, where `N` is the degree
of `P`. -/
noncomputable def cayley (P : ℂ[X]) (x y : ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k * ((x * (1 + w) + I * y * (1 - w)) ^ k * (1 + w) ^ (P.natDegree - k))

lemma differentiable_cayley (P : ℂ[X]) (x y : ℝ) : Differentiable ℂ (cayley P x y) := by
  unfold cayley; fun_prop

lemma cayley_zero (P : ℂ[X]) (x y : ℝ) : cayley P x y 0 = P.eval (x + y * I) := by
  rw [cayley, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

lemma cayley_eq (P : ℂ[X]) (x y : ℝ) {w t : ℂ} (h : x * (1 + w) + I * y * (1 - w) = (1 + w) * t) :
    cayley P x y w = (1 + w) ^ P.natDegree * P.eval t := by
  rw [cayley, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ P.natDegree := by have := Finset.mem_range.1 hk; omega
  have h1 : (1 + w) ^ P.natDegree = (1 + w) ^ (P.natDegree - k) * (1 + w) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [h, mul_pow, h1]
  ring

lemma circleMap_half (θ : ℝ) : circleMap 0 1 θ =
    ((Real.cos (θ / 2) : ℂ) + Real.sin (θ / 2) * I) ^ 2 := by
  have h1 : circleMap 0 1 θ = Complex.exp ((θ / 2 : ℝ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul, circleMap]
    simp only [ofReal_one, one_mul, zero_add]
    congr 1
    push_cast
    ring
  rw [h1, Complex.exp_mul_I, ofReal_cos, ofReal_sin]

lemma one_add_circleMap (θ : ℝ) : 1 + circleMap 0 1 θ =
    2 * Real.cos (θ / 2) * ((Real.cos (θ / 2) : ℂ) + Real.sin (θ / 2) * I) := by
  have h1 : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  rw [circleMap_half]
  linear_combination -h1 + (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq

lemma one_sub_circleMap (θ : ℝ) : 1 - circleMap 0 1 θ =
    -2 * I * Real.sin (θ / 2) * ((Real.cos (θ / 2) : ℂ) + Real.sin (θ / 2) * I) := by
  have h1 : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  rw [circleMap_half]
  linear_combination -h1 + (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq

lemma cayley_circleMap (P : ℂ[X]) (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    cayley P x y (circleMap 0 1 θ) = (1 + circleMap 0 1 θ) ^ P.natDegree *
      P.eval ((x + y * Real.tan (θ / 2) : ℝ) : ℂ) := by
  refine cayley_eq P x y ?_
  have h1 : (Real.cos (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast (cos_half_pos hθ).ne'
  rw [one_add_circleMap, one_sub_circleMap, Real.tan_eq_sin_div_cos]
  push_cast at h1 ⊢
  field_simp
  linear_combination (-(y * Complex.sin (θ / 2) *
    (Complex.cos (θ / 2) + Complex.sin (θ / 2) * I))) * I_sq

lemma one_add_circleMap_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) : 1 + circleMap 0 1 θ ≠ 0 := by
  intro h
  rw [one_add_circleMap] at h
  have h1 := congrArg Complex.re h
  have h2 : 2 * Real.cos (θ / 2) * Real.cos (θ / 2) = 0 := by
    simpa [Complex.mul_re, Complex.mul_im, -ofReal_cos, -ofReal_sin] using h1
  have h3 := cos_half_pos hθ
  exact (by positivity : 2 * Real.cos (θ / 2) * Real.cos (θ / 2) ≠ 0) h2

lemma ae_eval_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioo (-π) π), P.eval ((x + y * Real.tan (θ / 2) : ℝ) : ℂ) ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  have h1 : InjOn (fun θ : ℝ ↦ ((x + y * Real.tan (θ / 2) : ℝ) : ℂ)) (Ioo (-π) π) := by
    intro a ha b hb hab
    have h2 : x + y * Real.tan (a / 2) = x + y * Real.tan (b / 2) :=
      ofReal_injective hab
    exact injOn_tan_half ha hb (mul_left_cancel₀ hy (add_left_cancel h2))
  have h2 : (Ioo (-π) π ∩ (fun θ : ℝ ↦ ((x + y * Real.tan (θ / 2) : ℝ) : ℂ)) ⁻¹'
      (P.roots.toFinset : Set ℂ)).Finite := by
    have h3 := (P.roots.toFinset.finite_toSet).preimage
      (f := fun θ : Ioo (-π) π ↦ ((x + y * Real.tan ((θ : ℝ) / 2) : ℝ) : ℂ))
      (injOn_iff_injective.1 h1).injOn
    have h4 := h3.image (Subtype.val : Ioo (-π) π → ℝ)
    refine h4.subset fun θ hθ ↦ ⟨⟨θ, hθ.1⟩, hθ.2, rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2.measure_zero volume)] with θ h3 h4 h5
  exact h3 ⟨h4, by
    rw [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hP).2 h5⟩

/-- The inequality in the variable `τ`, with the kernel `1 / (1 + τ ^ 2)`. -/
lemma jensen_tau {P : ℂ[X]} (hP : P ≠ 0) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun τ : ℝ ↦ Real.log ‖P.eval ((x + y * τ : ℝ) : ℂ)‖ * (1 + τ ^ 2)⁻¹) ∧
    (P.eval (x + y * I : ℂ) ≠ 0 → Real.log ‖P.eval (x + y * I : ℂ)‖ ≤
      π⁻¹ * ∫ τ : ℝ, Real.log ‖P.eval ((x + y * τ : ℝ) : ℂ)‖ * (1 + τ ^ 2)⁻¹) := by
  set H := cayley P x y with hH
  have hHd : Differentiable ℂ H := differentiable_cayley P x y
  have hi1 : IntegrableOn (fun θ ↦ Real.log ‖H (circleMap 0 1 θ)‖) (Ioo (-π) π) :=
    integrableOn_Ioo_of_circleIntegrable (f := fun w ↦ Real.log ‖H w‖)
      (MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hHd.analyticAt z).meromorphicAt)
  have hi2 : IntegrableOn (fun θ ↦ Real.log ‖1 + circleMap 0 1 θ‖) (Ioo (-π) π) :=
    integrableOn_Ioo_of_circleIntegrable (f := fun w ↦ Real.log ‖1 + w‖)
      (MeromorphicOn.circleIntegrable_log_norm (f := fun w ↦ 1 + w) fun z _ ↦ by fun_prop)
  have hz : ∫ θ in Ioo (-π) π, Real.log ‖1 + circleMap 0 1 θ‖ = 0 := by
    have h1 := circleAverage_eq_Ioo fun w ↦ Real.log ‖1 + w‖
    have h2 : circleAverage (fun w ↦ Real.log ‖1 + w‖) 0 1 = 0 := by
      have := circleAverage_log_norm_sub_const_of_mem_closedBall (a := (-1 : ℂ)) (c := 0) (R := 1)
        (by simp)
      rw [Real.log_one] at this
      rw [← this]
      congr 1
      funext w
      rw [sub_neg_eq_add, add_comm]
    rw [h2] at h1
    have : (2 * π)⁻¹ ≠ 0 := by positivity
    exact ((mul_eq_zero.1 h1.symm).resolve_left this)
  have hae : (fun θ : ℝ ↦ Real.log ‖P.eval ((x + y * Real.tan (θ / 2) : ℝ) : ℂ)‖ / 2)
      =ᵐ[volume.restrict (Ioo (-π) π)] fun θ ↦ (Real.log ‖H (circleMap 0 1 θ)‖ -
        P.natDegree * Real.log ‖1 + circleMap 0 1 θ‖) / 2 := by
    filter_upwards [ae_eval_ne_zero hP x hy, ae_restrict_mem measurableSet_Ioo] with θ h1 h2
    have h3 := one_add_circleMap_ne_zero h2
    rw [hH, cayley_circleMap P x y h2, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 h3)) (norm_ne_zero_iff.2 h1), Real.log_pow]
    ring
  have hi3 := (hi1.sub (hi2.const_mul (P.natDegree : ℝ))).div_const 2
  refine ⟨(integrable_kernel_iff fun τ ↦ Real.log ‖P.eval ((x + y * τ : ℝ) : ℂ)‖).2
    (hi3.congr hae.symm), fun h0 ↦ ?_⟩
  have h1 := log_norm_le_circleAverage hHd (by rwa [hH, cayley_zero])
  rw [circleAverage_eq_Ioo fun w ↦ Real.log ‖H w‖] at h1
  rw [integral_kernel fun τ ↦ Real.log ‖P.eval ((x + y * τ : ℝ) : ℂ)‖, integral_congr_ae hae,
    integral_div, integral_sub hi1 (hi2.const_mul _), integral_const_mul, hz, mul_zero, sub_zero,
    ← cayley_zero]
  refine h1.trans_eq ?_
  field_simp

/-- **Jensen's inequality in a half-plane.** For a nonzero polynomial `P` and `y ≠ 0` the product
of `log ‖P‖` and the Poisson kernel is integrable over the real line, and
`log ‖P (x + i y)‖` is at most the Poisson integral if `P (x + i y) ≠ 0`. (If `P (x + i y) = 0`,
then the left-hand side is `-∞` in the usual convention, but `Real.log 0 = 0`.) -/
theorem log_norm_eval_le_poisson {P : ℂ[X]} (hP : P ≠ 0) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun t : ℝ ↦ Real.log ‖P.eval (t : ℂ)‖ * (|y| / ((t - x) ^ 2 + y ^ 2))) ∧
    (P.eval (x + y * I : ℂ) ≠ 0 → Real.log ‖P.eval (x + y * I : ℂ)‖ ≤
      1 / π * ∫ t : ℝ, Real.log ‖P.eval (t : ℂ)‖ * (|y| / ((t - x) ^ 2 + y ^ 2))) := by
  obtain ⟨h1, h2⟩ := jensen_tau hP x hy
  set F : ℝ → ℝ := fun t ↦ Real.log ‖P.eval (t : ℂ)‖ * (|y| / ((t - x) ^ 2 + y ^ 2)) with hF
  have h3 : (fun τ : ℝ ↦ Real.log ‖P.eval ((x + y * τ : ℝ) : ℂ)‖ * (1 + τ ^ 2)⁻¹) =
      fun τ ↦ |y| * F (x + y * τ) := by
    funext τ
    have h4 : 0 < 1 + τ ^ 2 := by positivity
    have h5 : |y| * (|y| / ((x + y * τ - x) ^ 2 + y ^ 2)) = (1 + τ ^ 2)⁻¹ := by
      rw [show (x + y * τ - x) ^ 2 + y ^ 2 = y ^ 2 * (1 + τ ^ 2) by ring, ← mul_div_assoc,
        abs_mul_abs_self]
      field_simp
    rw [hF, ← h5]
    ring
  have hy' : |y| ≠ 0 := abs_ne_zero.2 hy
  constructor
  · rw [h3] at h1
    have h4 : Integrable fun τ ↦ F (x + y * τ) := by
      refine (h1.const_mul |y|⁻¹).congr (ae_of_all _ fun τ ↦ ?_)
      field_simp
    have h5 : Integrable fun t ↦ F (x + t) := (integrable_comp_mul_left_iff _ hy).1 h4
    refine (h5.comp_add_left (-x)).congr (ae_of_all _ fun t ↦ ?_)
    change F (x + (-x + t)) = F t
    rw [add_neg_cancel_left]
  · intro h0
    refine (h2 h0).trans_eq ?_
    rw [h3, integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ F (x + t)) y,
      integral_add_left_eq_self F x, smul_eq_mul, abs_inv, one_div, mul_inv_cancel_left₀ hy']

end KrooLAlphaSpheres
