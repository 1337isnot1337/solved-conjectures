import Conjectures.ErdosTuranConjugacyClassOrders.Decay
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The local limit estimate

The point probabilities of `∑_{k ∈ I} k G_k` agree with the Gaussian density up to `O(t²)`.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- The weighted sum `∑_{k ∈ I} k G_k`. -/
def wsum (I : Finset ℕ) (ω : ℕ → ℕ) : ℕ := ∑ k ∈ I, k * ω k

lemma measurable_wsum (I : Finset ℕ) : Measurable (wsum I) := by
  unfold wsum
  exact Finset.measurable_sum _ fun k _ => (show Measurable fun ω : ℕ → ℕ => ω k from measurable_pi_apply k).const_mul k

lemma integral_geom {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) (α : ℝ) :
    ∫ ω, Complex.exp (Complex.I * α * (ω k : ℂ)) ∂(model t) =
      Complex.exp (logFactor (exp (-(t * k))) α) := by
  have hx := exp_mem ht hk
  have h1 : ∫ ω, Complex.exp (Complex.I * α * (ω k : ℂ)) ∂(model t) =
      ∫ j : ℕ, Complex.exp (Complex.I * α * (j : ℂ)) ∂(geometricMeasure (succProb t k)) := by
    rw [← Measure.infinitePi_map_eval (fun k => geometricMeasure (succProb t k)) k,
      integral_map (measurable_pi_apply k).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [h1, integral_geometricMeasure (succProb_ne_zero ht k), coe_succProb ht hk,
    exp_logFactor hx.1 hx.2]
  set x := exp (-(t * k)) with hxdef
  have h2 : ∀ n : ℕ, (((1 - (1 - x)) ^ n * (1 - x) : ℝ)) • Complex.exp (Complex.I * α * (n : ℂ)) =
      (1 - x) * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ n := by
    intro n
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.real_smul]
    push_cast
    rw [show (n : ℂ) * (Complex.I * α) = Complex.I * α * n by ring]
    ring
  rw [tsum_congr h2, tsum_mul_left, tsum_geometric_of_norm_lt_one
    (by rw [norm_mul_exp hx.1]; exact hx.2)]
  rfl

/-- The characteristic function of `∑_{k ∈ I} k G_k`. -/
lemma integral_exp_wsum {t : ℝ} (ht : 0 < t) {I : Finset ℕ} (h0 : 0 ∉ I) (θ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * θ * (wsum I ω : ℂ)) ∂(model t) = charS t I θ := by
  have hind := (model_iIndepFun t).precomp (Subtype.val_injective (p := (· ∈ I)))
  have h := hind.integral_fun_prod_comp
    (f := fun (k : I) (j : ℕ) => Complex.exp (Complex.I * ((k : ℕ) * θ : ℝ) * (j : ℂ)))
    (fun k => (measurable_pi_apply _).aemeasurable)
    (fun k => (measurable_of_countable _).aestronglyMeasurable)
  have e1 : ∀ ω : ℕ → ℕ, Complex.exp (Complex.I * θ * (wsum I ω : ℂ)) =
      ∏ k : I, Complex.exp (Complex.I * ((k : ℕ) * θ : ℝ) * (ω k : ℂ)) := by
    intro ω
    rw [Finset.prod_coe_sort I fun k => Complex.exp (Complex.I * ((k : ℕ) * θ : ℝ) * (ω k : ℂ)),
      ← Complex.exp_sum, wsum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e1]
  refine h.trans ?_
  rw [charS, Complex.exp_sum, ← Finset.prod_coe_sort I]
  exact Finset.prod_congr rfl fun k _ => integral_geom ht (fun h => h0 (h ▸ k.2)) _

lemma integral_exp_int (j : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (Complex.I * θ * (j : ℂ)) = if j = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : Complex.I * (j : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have e : ∀ θ : ℝ, Complex.exp (Complex.I * θ * (j : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * θ) := fun θ => by congr 1; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff, sub_eq_zero]
    left
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨j, by push_cast; ring⟩

/-- Fourier inversion. -/
lemma inversion {t : ℝ} (ht : 0 < t) {I : Finset ℕ} (h0 : 0 ∉ I) (m : ℤ) :
    ((2 * π * (model t).real {ω | (wsum I ω : ℤ) = m} : ℝ) : ℂ) =
      ∫ θ in (-π)..π, charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ))) := by
  have hms : MeasurableSet {ω | (wsum I ω : ℤ) = m} :=
    ((measurable_of_countable (fun j : ℕ => (j : ℤ))).comp (measurable_wsum I))
      (measurableSet_singleton m)
  have h1 : ∀ θ : ℝ, charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ))) =
      ∫ ω, Complex.exp (Complex.I * θ * (((wsum I ω : ℤ) - m : ℤ) : ℂ)) ∂(model t) := by
    intro θ
    rw [← integral_exp_wsum ht h0, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_integral_swap]
  · simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      integral_exp_int]
    have : (fun ω => if (wsum I ω : ℤ) - m = 0 then (2 * π : ℂ) else 0) =
        Set.indicator {ω | (wsum I ω : ℤ) = m} fun _ => (2 * π : ℂ) := by
      ext ω; simp [Set.indicator, sub_eq_zero]
    rw [this, integral_indicator_const _ hms, Complex.real_smul]
    push_cast; ring
  · refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have h2 : Measurable fun p : ℝ × (ℕ → ℕ) => (((wsum I p.2 : ℤ) - m : ℤ) : ℂ) :=
        (measurable_of_countable (fun j : ℕ => (((j : ℤ) - m : ℤ) : ℂ))).comp
          ((measurable_wsum I).comp measurable_snd)
      have h3 : Measurable fun p : ℝ × (ℕ → ℕ) => ((p.1 : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp measurable_fst
      exact Complex.measurable_exp.comp ((h3.const_mul Complex.I).mul h2)
    · simp only [Function.uncurry]
      rw [show Complex.I * (p.1 : ℂ) * (((wsum I p.2 : ℤ) - m : ℤ) : ℂ) =
        ((p.1 * (((wsum I p.2 : ℤ) - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_sub_le {z w : ℂ} {M : ℝ} (hz : z.re ≤ M) (hw : w.re ≤ M) :
    ‖Complex.exp z - Complex.exp w‖ ≤ exp M * ‖z - w‖ := by
  refine (convex_halfSpace_re_le M).norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
    (fun x _ => Complex.differentiableAt_exp) (fun x hx => ?_) hw hz
  rw [Complex.deriv_exp, Complex.norm_exp]
  exact Real.exp_le_exp.2 hx

lemma cube_gauss_le {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    |θ| ^ 3 * exp (-(a * θ ^ 2)) ≤ 4 / √a ^ 3 * exp (-(a / 2) * θ ^ 2) := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hs2 : √a ^ 2 = a := Real.sq_sqrt ha.le
  set y := √a * |θ| with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = a * θ ^ 2 := by rw [hy, mul_pow, hs2, sq_abs]
  have h1 := Real.quadratic_le_exp_of_nonneg (x := y ^ 2 / 2) (by positivity)
  have h2 : y ^ 3 ≤ 4 * exp (y ^ 2 / 2) := by nlinarith [sq_nonneg (y - 1), sq_nonneg (y * (y - 1)), sq_nonneg y]
  have e : exp (-(a / 2) * θ ^ 2) = exp (y ^ 2 / 2) * exp (-(a * θ ^ 2)) := by
    rw [← Real.exp_add, hy2]; congr 1; ring
  rw [e, ← mul_assoc]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc |θ| ^ 3 * √a ^ 3 = y ^ 3 := by rw [hy]; ring
    _ ≤ _ := h2

lemma integrable_cube_gauss {a : ℝ} (ha : 0 < a) :
    Integrable fun θ : ℝ => |θ| ^ 3 * exp (-(a * θ ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (4 / √a ^ 3)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact cube_gauss_le ha θ

lemma integral_cube_gauss_le {a : ℝ} (ha : 0 < a) :
    ∫ θ : ℝ, |θ| ^ 3 * exp (-(a * θ ^ 2)) ≤ 12 / a ^ 2 := by
  have h := integral_mono (integrable_cube_gauss ha)
    ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (4 / √a ^ 3)) (cube_gauss_le ha)
  refine h.trans ?_
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hs2 : √a ^ 2 = a := Real.sq_sqrt ha.le
  rw [integral_const_mul, integral_gaussian, show π / (a / 2) = 2 * π / a by field_simp,
    Real.sqrt_div (by positivity)]
  have h3 : √(2 * π) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d2]
  calc 4 / √a ^ 3 * (√(2 * π) / √a) = 4 * √(2 * π) / (√a ^ 2) ^ 2 := by field_simp
    _ ≤ 4 * 3 / a ^ 2 := by rw [hs2]; gcongr
    _ = _ := by norm_num

/-- The Gaussian point density at `m`. -/
noncomputable def gaussPt (μ v m : ℝ) : ℝ := 1 / √(2 * π * v) * exp (-(m - μ) ^ 2 / (2 * v))

lemma gauss_fourier {v : ℝ} (hv : 0 < v) (s : ℝ) :
    ∫ θ : ℝ, Complex.exp (-(Complex.I * θ * (s : ℂ))) * ((exp (-(v * θ ^ 2 / 2)) : ℝ) : ℂ) =
      ((2 * π * gaussPt 0 v s : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := ((v / 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) (-(s : ℂ))
  have e : ∀ θ : ℝ, Complex.exp (-(Complex.I * θ * (s : ℂ))) *
      ((exp (-(v * θ ^ 2 / 2)) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (-(s : ℂ)) * θ) * Complex.exp (-((v / 2 : ℝ) : ℂ) * θ ^ 2) := by
    intro θ
    rw [Complex.ofReal_exp]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  simp_rw [e]
  rw [h, gaussPt]
  have h1 : ((π : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * π / v) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    congr 1
    · push_cast; field_simp
    · push_cast; rfl
  have h2 : √(2 * π / v) = 2 * π * (1 / √(2 * π * v)) := by
    have : √(2 * π * v) * √(2 * π / v) = 2 * π := by
      rw [← Real.sqrt_mul (by positivity), show 2 * π * v * (2 * π / v) = (2 * π) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    have h3 : 0 < √(2 * π * v) := Real.sqrt_pos.2 (by positivity)
    field_simp
    linarith
  rw [h1, h2]
  push_cast
  rw [mul_assoc (2 * (π : ℂ))]
  congr 3
  field_simp; ring

/-- The constant in the local limit estimate. -/
def localC : ℝ := 10 ^ 17

/-- Pointwise comparison of the centred characteristic function with the Gaussian. -/
lemma charS_compare {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) {I : Finset ℕ} (hI : Dense t I)
    {θ : ℝ} (hπ : |θ| ≤ π) :
    ‖charS t I θ * Complex.exp (-(Complex.I * θ * (meanS t I : ℂ))) -
        ((exp (-(varS t I * θ ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      1537 / t ^ 4 * (|θ| ^ 3 * exp (-(1 / (1000000 * t ^ 3) * θ ^ 2))) + 24576 * t ^ 3 := by
  have hv := varS_ge ht ht1 hI
  have hG : -(varS t I * θ ^ 2 / 2) ≤ -(1 / (1000000 * t ^ 3) * θ ^ 2) := by
    have : 1 / (1000000 * t ^ 3) ≤ varS t I / 2 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hv (by norm_num : (0 : ℝ) ≤ 2))
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht 3]
    nlinarith [sq_nonneg θ]
  set F := ∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ) with hF
  have e1 : charS t I θ * Complex.exp (-(Complex.I * θ * (meanS t I : ℂ))) =
      Complex.exp (F - Complex.I * ((meanS t I * θ : ℝ) : ℂ)) := by
    rw [charS, ← hF, ← Complex.exp_add]; congr 1; push_cast; ring
  have hre : (F - Complex.I * ((meanS t I * θ : ℝ) : ℂ)).re = F.re := by
    rw [Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im]; ring
  rw [e1]
  rcases le_or_gt |θ| (20 * t) with h | h
  · rw [Complex.ofReal_exp]
    have h1 := norm_exp_sub_le (z := F - Complex.I * ((meanS t I * θ : ℝ) : ℂ))
      (w := ((-(varS t I * θ ^ 2 / 2) : ℝ) : ℂ)) (M := -(1 / (1000000 * t ^ 3) * θ ^ 2))
      (by rw [hre]; refine (re_near ht ht1 hI h).trans (le_of_eq ?_); ring)
      (by rw [Complex.ofReal_re]; exact hG)
    refine h1.trans ?_
    have h2 := sum_logFactor_taylor ht hI.1 θ
    rw [← hF] at h2
    have h3 : F - Complex.I * ((meanS t I * θ : ℝ) : ℂ) - ((-(varS t I * θ ^ 2 / 2) : ℝ) : ℂ) =
        F - Complex.I * ((meanS t I * θ : ℝ) : ℂ) + ((varS t I * θ ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h3]
    calc _ ≤ exp (-(1 / (1000000 * t ^ 3) * θ ^ 2)) * (1536 / t ^ 4 * |θ| ^ 3) := by gcongr
      _ ≤ exp (-(1 / (1000000 * t ^ 3) * θ ^ 2)) * (1537 / t ^ 4 * |θ| ^ 3) + 0 := by
          rw [add_zero]; gcongr; norm_num
      _ ≤ _ := by
          refine add_le_add (le_of_eq (by ring)) (by positivity)
  · refine (norm_sub_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
      have h4 : 1 ≤ 1537 / t ^ 4 * |θ| ^ 3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (20 * t) ^ 3 ≤ |θ| ^ 3 := by gcongr
        have h5 : t ^ 4 ≤ t ^ 3 := by nlinarith [pow_pos ht 3]
        nlinarith [pow_pos ht 3]
      calc exp (-(varS t I * θ ^ 2 / 2)) ≤ 1 * exp (-(1 / (1000000 * t ^ 3) * θ ^ 2)) := by
            rw [one_mul]; exact Real.exp_le_exp.2 hG
        _ ≤ (1537 / t ^ 4 * |θ| ^ 3) * exp (-(1 / (1000000 * t ^ 3) * θ ^ 2)) := by gcongr
        _ = _ := by ring
    · rw [Complex.norm_exp, hre]
      refine (Real.exp_le_exp.2 (re_far ht ht1 hI h hπ)).trans ?_
      have h6 := Real.pow_div_factorial_le_exp (1 / (16 * t)) (by positivity) 3
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) h6).trans (le_of_eq ?_)
      norm_num [Nat.factorial]; field_simp; norm_num

/-- **Local estimate (2).** Uniformly in the integer `m` and in the set `I` of sizes. -/
theorem local_estimate {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) {I : Finset ℕ} (hI : Dense t I)
    (m : ℤ) :
    |(model t).real {ω | (wsum I ω : ℤ) = m} - gaussPt (meanS t I) (varS t I) m| ≤
      localC * t ^ 2 := by
  have hv : 0 < varS t I := lt_of_lt_of_le (by positivity) (varS_ge ht ht1 hI)
  set c := 1 / (1000000 * t ^ 3) with hc
  have hcpos : 0 < c := by positivity
  set g : ℝ → ℂ := fun θ => ((exp (-(varS t I * θ ^ 2 / 2)) : ℝ) : ℂ) with hg
  set u : ℝ → ℂ := fun θ => Complex.exp (-(Complex.I * θ * ((m - meanS t I : ℝ) : ℂ))) with hu
  have hunorm : ∀ θ, ‖u θ‖ = 1 := fun θ => by
    simp only [hu]
    rw [show -(Complex.I * (θ : ℂ) * ((m - meanS t I : ℝ) : ℂ)) =
      ((-(θ * (m - meanS t I)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hucont : Continuous u := by fun_prop
  have hgauss : gaussPt 0 (varS t I) (m - meanS t I) = gaussPt (meanS t I) (varS t I) m := by
    rw [gaussPt, gaussPt, sub_zero]
  have hgint : Integrable fun θ => u θ * g θ := by
    have h1 : Integrable fun θ : ℝ => exp (-(varS t I / 2) * θ ^ 2) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, hunorm, one_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact le_of_eq (by congr 1; ring)
  have hcs : Continuous fun θ => charS t I θ := by
    have : (fun θ => charS t I θ) = fun θ =>
        ∏ k ∈ I, (1 - (exp (-(t * k)) : ℂ)) /
          (1 - exp (-(t * k)) * Complex.exp (Complex.I * ((k * θ : ℝ) : ℂ))) := by
      funext θ
      rw [charS, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hx := exp_mem ht (k := k) fun h => hI.1 (h ▸ hk)
      exact exp_logFactor hx.1 hx.2 _
    rw [this]
    refine continuous_finsetProd _ fun k hk => Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_
    have hx := exp_mem ht (k := k) fun h => hI.1 (h ▸ hk)
    exact one_sub_ne hx.1 hx.2 _
  set S := Set.Ioc (-π) π with hS
  have hinv : ((2 * π * (model t).real {ω | (wsum I ω : ℤ) = m} : ℝ) : ℂ) =
      ∫ θ, S.indicator (fun θ => charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ)))) θ := by
    rw [inversion ht hI.1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_indicator measurableSet_Ioc]
  have hcint : Integrable
      (S.indicator (fun θ => charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ))))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have hdiff : ((2 * π * ((model t).real {ω | (wsum I ω : ℤ) = m} -
      gaussPt (meanS t I) (varS t I) m) : ℝ) : ℂ) =
      ∫ θ, (S.indicator (fun θ => charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ)))) θ -
        u θ * g θ) := by
    rw [integral_sub hcint hgint, ← hinv, gauss_fourier hv, hgauss]
    push_cast; ring
  have hbound : ∀ θ, ‖S.indicator (fun θ => charS t I θ *
      Complex.exp (-(Complex.I * θ * (m : ℂ)))) θ - u θ * g θ‖ ≤
      1537 / t ^ 4 * (|θ| ^ 3 * exp (-(c * θ ^ 2))) + S.indicator (fun _ => 24576 * t ^ 3) θ := by
    intro θ
    by_cases hθ : θ ∈ S
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
      have habs : |θ| ≤ π := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      have e : charS t I θ * Complex.exp (-(Complex.I * θ * (m : ℂ))) - u θ * g θ =
          u θ * (charS t I θ * Complex.exp (-(Complex.I * θ * (meanS t I : ℂ))) - g θ) := by
        rw [mul_sub]
        congr 1
        rw [mul_left_comm, hu]
        simp only
        rw [← Complex.exp_add]
        congr 2; push_cast; ring
      rw [e, norm_mul, hunorm, one_mul]
      exact charS_compare ht ht1 hI habs
    · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, zero_sub, norm_neg, norm_mul,
        hunorm, one_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
      have h1 : 1 ≤ |θ| := by
        by_contra h
        push Not at h
        rw [abs_lt] at h
        exact hθ ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hvb := varS_ge ht ht1 hI
      have hG : -(varS t I * θ ^ 2 / 2) ≤ -(c * θ ^ 2) := by
        have : c ≤ varS t I / 2 := by
          refine le_trans ?_ (div_le_div_of_nonneg_right hvb (by norm_num : (0 : ℝ) ≤ 2))
          rw [hc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos ht 3]
        nlinarith [sq_nonneg θ]
      have h4 : 1 ≤ 1537 / t ^ 4 * |θ| ^ 3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h2 : 1 ≤ |θ| ^ 3 := one_le_pow₀ h1
        have h3 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le (by linarith)
        nlinarith
      calc exp (-(varS t I * θ ^ 2 / 2)) ≤ 1 * exp (-(c * θ ^ 2)) := by
            rw [one_mul]; exact Real.exp_le_exp.2 hG
        _ ≤ (1537 / t ^ 4 * |θ| ^ 3) * exp (-(c * θ ^ 2)) := by gcongr
        _ = _ := by ring
  have hi1 := (integrable_cube_gauss hcpos).const_mul (1537 / t ^ 4)
  have hi2 : Integrable (S.indicator (fun _ : ℝ => 24576 * t ^ 3)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  have h := norm_integral_le_of_norm_le (hi1.add hi2) (Eventually.of_forall hbound)
  rw [← hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    at h
  simp only [Pi.add_apply] at h
  rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
    smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])] at h
  have h5 := integral_cube_gauss_le hcpos
  have h6 : 1537 / t ^ 4 * ∫ θ : ℝ, |θ| ^ 3 * exp (-(c * θ ^ 2)) ≤
      1537 * 12 * 10 ^ 12 * t ^ 2 := by
    calc _ ≤ 1537 / t ^ 4 * (12 / c ^ 2) := by gcongr
      _ = _ := by rw [hc]; field_simp; ring
  have h7 : (π - -π) * (24576 * t ^ 3) ≤ 24576 * 8 * t ^ 2 := by
    have : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_pos_of_pos ht]
    nlinarith [Real.pi_lt_four, Real.pi_pos, pow_pos ht 3, sq_pos_of_pos ht]
  have h8 := abs_nonneg ((model t).real {ω | (wsum I ω : ℤ) = m} -
    gaussPt (meanS t I) (varS t I) m)
  rw [localC]
  nlinarith [Real.pi_gt_three, sq_pos_of_pos ht]

end ErdosTuranConjugacyClassOrders
