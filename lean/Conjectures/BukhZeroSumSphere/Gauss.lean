import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Conjectures.BukhZeroSumSphere.Moments

/-!
# Exponential moments of diagonal quadratic forms

The exponential moment of a trace-free diagonal quadratic form under a standard Gaussian vector,
and the resulting bound for the uniform probability on the sphere. The latter uses that a Gaussian
vector is invariant under isometries and Jensen's inequality for its length.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

theorem gauss_density (a : ℝ) (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2) =
    (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
  rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  · simp
  · simp; ring

theorem integrable_exp_sq {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have h := (integrable_exp_neg_mul_sq (sub_pos.mpr ha)).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [← gauss_density, toReal_gaussianPDF, mul_comm]

theorem integral_exp_sq {a : ℝ} (ha : a < 1 / 2) :
    ∫ x : ℝ, Real.exp (a * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gauss_density]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have : 1 / 2 - a ≠ 0 := (sub_pos.mpr ha).ne'
  have : 1 - 2 * a ≠ 0 := by linarith [sub_pos.mpr ha] |> fun h : 0 < 1 - 2 * a => h.ne'
  field_simp

theorem integral_exp_sq_le {a : ℝ} (ha : |a| ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (a * x ^ 2) ∂gaussianReal 0 1 ≤ Real.exp (a + 4 * a ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  rw [integral_exp_sq (by linarith)]
  have h3 : 0 < 1 - 2 * a := by linarith
  refine inv_le_of_inv_le₀ (Real.exp_pos _) ?_
  rw [← Real.exp_neg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Real.exp_nat_mul, ← one_div_one_div (1 - 2 * a), one_div, one_div]
  rw [show ((2 : ℕ) : ℝ) * -(a + 4 * a ^ 2) = -(2 * a + 8 * a ^ 2) by push_cast; ring, Real.exp_neg]
  refine inv_anti₀ (by positivity) (le_trans ?_ (Real.add_one_le_exp _))
  rw [inv_le_iff_one_le_mul₀ h3]
  nlinarith [mul_nonneg (sq_nonneg a) h3.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_basis_sum (b : OrthonormalBasis ι ℝ E) (y : ι → ℝ) (i : ι) :
    ⟪b i, ∑ j, y j • b j⟫ = y i := by
  classical
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

theorem measurable_basis_sum (b : OrthonormalBasis ι ℝ E) :
    Measurable fun y : ι → ℝ => ∑ j, y j • b j := by fun_prop

theorem integrable_exp_quad (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, c i < 1 / 2) :
    Integrable (fun x => Real.exp (∑ i, c i * ⟪b i, x⟫ ^ 2)) (stdGaussian E) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integrable_map_measure
    (by fun_prop) (measurable_basis_sum b).aemeasurable]
  simp only [Function.comp_def, inner_basis_sum, Real.exp_sum]
  exact Integrable.fintype_prod fun i => integrable_exp_sq (hc i)

theorem integral_exp_quad_le (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1 / 4)
    (h0 : ∑ i, c i = 0) :
    ∫ x, Real.exp (∑ i, c i * ⟪b i, x⟫ ^ 2) ∂stdGaussian E ≤ Real.exp (4 * ∑ i, c i ^ 2) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map
    (measurable_basis_sum b).aemeasurable (by fun_prop)]
  simp only [inner_basis_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (c i * x ^ 2))]
  calc _ ≤ ∏ i, Real.exp (c i + 4 * c i ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
          fun i _ => integral_exp_sq_le (hc i)
    _ = _ := by rw [← Real.exp_sum, Finset.sum_add_distrib, h0, zero_add, Finset.mul_sum]

theorem integrable_norm_sq : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero

theorem integral_norm_sq : ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have h1 (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := by
    have := b.sum_sq_norm_inner_right x
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.symm
  have h2 (i) : ∫ x, ⟪b i, x⟫ ^ 2 ∂stdGaussian E = 1 := by
    have h3 := variance_dual_stdGaussian (innerSL ℝ (b i))
    have h4 := integral_strongDual_stdGaussian (E := E) (innerSL ℝ (b i))
    rw [variance_eq_sub (by exact IsGaussian.memLp_dual _ _ _ (by simp)), h4] at h3
    simpa [b.orthonormal.1] using h3
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp [h2]
  · refine integrable_norm_sq.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => ⟪b i, x⟫ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)

variable [Nontrivial E]

/-- The exponential moment of a trace-free diagonal quadratic form on the sphere. -/
theorem integral_exp_sphere_le (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1 / 4)
    (h0 : ∑ i, c i = 0) :
    ∫ x, Real.exp (finrank ℝ E * ∑ i, c i * ⟪b i, x⟫ ^ 2) ∂sph E ≤
      Real.exp (4 * ∑ i, c i ^ 2) := by
  let q : E → ℝ := fun x => ∑ i, c i * ⟪b i, x⟫ ^ 2
  have hq : Continuous q := by fun_prop
  have hqs (r : ℝ) (y : E) : q (r • y) = r ^ 2 * q y := by
    simp only [q, inner_smul_right, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hqb (y : E) : q y ≤ 1 / 4 * ‖y‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right y
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (abs_le.mp (hc i)).2 (sq_nonneg _)
  have hexp : Integrable (fun x : E => Real.exp (1 / 4 * ‖x‖ ^ 2)) (stdGaussian E) := by
    refine (integrable_exp_quad b (c := fun _ => 1 / 4) (by norm_num)).congr
      (ae_of_all _ fun x => ?_)
    have := b.sum_sq_norm_inner_right x
    simp only [Real.norm_eq_abs, sq_abs] at this
    simp only [← Finset.mul_sum, this]
  -- the integrand after replacing the direction by an independent uniform one
  have hint : Integrable (fun p : E × E => Real.exp (‖p.2‖ ^ 2 * q p.1))
      ((sph E).prod (stdGaussian E)) := by
    refine (hexp.comp_snd (sph E)).mono' (by fun_prop) ?_
    have h1 : ∀ᵐ p : E × E ∂(sph E).prod (stdGaussian E), ‖p.1‖ = 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_norm
    filter_upwards [h1] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have := hqb p.1
    rw [hp] at this
    nlinarith [sq_nonneg ‖p.2‖]
  have h1 : ∫ x, Real.exp (q x) ∂stdGaussian E =
      ∫ y, ∫ x, Real.exp (‖x‖ ^ 2 * q y) ∂stdGaussian E ∂sph E := by
    rw [integral_integral_swap hint]
    have hF : Integrable (fun p : O E × E => Real.exp (q (act p.1 p.2)))
        ((haar E).prod (stdGaussian E)) := by
      refine (hexp.comp_snd (haar E)).mono'
        ((Real.continuous_exp.comp (hq.comp continuous_act)).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have := hqb (act p.1 p.2)
      rwa [norm_act] at this
    have h2 : ∀ k : O E, ∫ x, Real.exp (q (act k x)) ∂stdGaussian E =
        ∫ x, Real.exp (q x) ∂stdGaussian E := fun k => by
      have h3 := stdGaussian_map (E := E) (Unitary.linearIsometryEquiv k)
      conv_rhs => rw [← h3]
      rw [integral_map (LinearIsometryEquiv.continuous _).measurable.aemeasurable (by fun_prop)]
      rfl
    calc _ = ∫ k, ∫ x, Real.exp (q (act k x)) ∂stdGaussian E ∂haar E := by simp [h2]
      _ = ∫ x, ∫ k, Real.exp (q (act k x)) ∂haar E ∂stdGaussian E := integral_integral_swap hF
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hu : ∃ u : E, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
          by_cases hx : x = 0
          · exact ⟨pole E, norm_pole E, by simp [hx]⟩
          · exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)], by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]⟩
        obtain ⟨u, hu, hxu⟩ := hu
        have h4 (k : O E) : q (act k x) = ‖x‖ ^ 2 * q (act k u) := by
          conv_lhs => rw [hxu]
          rw [act_smul, hqs]
        simp only [h4]
        rw [← (mp_act hu).map_eq, integral_map (measurable_act_left u).aemeasurable (by fun_prop)]
  refine le_trans ?_ ((integral_exp_quad_le b hc h0))
  change _ ≤ ∫ x, Real.exp (q x) ∂stdGaussian E
  rw [h1]
  refine integral_mono_ae (integrable_of_continuous (by fun_prop)) hint.integral_prod_left ?_
  filter_upwards [ae_norm, hint.prod_right_ae] with y hy hy'
  have hi : Integrable (fun x : E => ‖x‖ ^ 2 * q y) (stdGaussian E) := integrable_norm_sq.mul_const _
  have h5 := convexOn_exp.map_integral_le (μ := stdGaussian E) Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun x => Set.mem_univ _) hi hy'
  rwa [integral_mul_const, integral_norm_sq] at h5

end BukhZeroSumSphere
