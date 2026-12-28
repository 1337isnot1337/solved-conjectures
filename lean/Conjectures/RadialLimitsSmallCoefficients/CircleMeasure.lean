import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Normalized Lebesgue measure on the unit circle

The measure `mT` is the Haar probability measure on `Circle`.  This file relates it to angles and
circle averages, and proves that power maps preserve it, a mean value bound, Parseval's identity
for polynomials, and the approximation in measure of measurable functions by trigonometric
polynomials `ζ ^ (-d) * Q ζ`.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real ENNReal

namespace RadialLimitsSmallCoefficients

noncomputable section

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The normalized Lebesgue (Haar probability) measure on the unit circle. -/
def mT : Measure Circle := Measure.haarMeasure ⊤

instance : Measure.IsHaarMeasure mT := by unfold mT; infer_instance

instance : IsProbabilityMeasure mT :=
  ⟨by simpa [mT] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩

theorem toCircle_homeo : (AddCircle.toCircle (T := 2 * π)) =
    AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne' :=
  funext fun x => (AddCircle.homeomorphCircle_apply _ x).symm

theorem toCircle_emb : MeasurableEmbedding (AddCircle.toCircle (T := 2 * π)) := by
  rw [toCircle_homeo]; exact Homeomorph.measurableEmbedding _

/-- The angle map from the additive circle carries normalized Haar measure to `mT`. -/
theorem map_toCircle :
    Measure.map (AddCircle.toCircle (T := 2 * π)) AddCircle.haarAddCircle = mT := by
  have hc : Continuous (AddCircle.toCircle (T := 2 * π)) := AddCircle.continuous_toCircle
  set ν := Measure.map (AddCircle.toCircle (T := 2 * π)) AddCircle.haarAddCircle with hν
  have hp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance
  have hs : Function.Surjective (AddCircle.toCircle (T := 2 * π)) := by
    rw [toCircle_homeo]; exact Homeomorph.surjective _
  have hinv : ν.IsMulLeftInvariant := by
    refine ⟨fun c => ?_⟩
    obtain ⟨b, rfl⟩ := hs c
    rw [hν, Measure.map_map (measurable_const_mul _) hc.measurable]
    have : (fun x => AddCircle.toCircle b * x) ∘ (AddCircle.toCircle (T := 2 * π)) =
        AddCircle.toCircle ∘ (fun x => b + x) := by
      ext x; simp [AddCircle.toCircle_add]
    rw [this, ← Measure.map_map hc.measurable (measurable_const_add _), map_add_left_eq_self]
  have := Measure.haarMeasure_unique ν (⊤ : TopologicalSpace.PositiveCompacts Circle)
  rw [this]; simp [mT]

/-- A property holds almost everywhere on the circle exactly when it holds for almost every
angle in `[0, 2π)`. -/
theorem ae_mT_iff {p : Circle → Prop} :
    (∀ᵐ ζ ∂mT, p ζ) ↔ ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) (2 * π))), p (Circle.exp t) := by
  have h1 : (∀ᵐ ζ ∂mT, p ζ) ↔ ∀ᵐ x : AddCircle (2 * π), p (AddCircle.toCircle x) := by
    rw [← map_toCircle, toCircle_emb.ae_map_iff, AddCircle.volume_eq_smul_haarAddCircle]
    rw [Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos])]
  have h2 : MeasurePreserving (AddCircle.measurableEquivIoc (2 * π) 0) volume
      (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (T := 2 * π) (a := 0)
  have h3 : volume.restrict (Ico (0 : ℝ) (2 * π)) = volume.restrict (Ioc (0 : ℝ) (0 + 2 * π)) := by
    rw [zero_add]; exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [h1, h3, ae_restrict_iff_subtype measurableSet_Ioc, ← h2.map_eq,
    (AddCircle.measurableEquivIoc (2 * π) 0).measurableEmbedding.ae_map_iff]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  obtain ⟨y, rfl⟩ := (AddCircle.measurableEquivIoc (2 * π) 0).symm.surjective x
  rw [MeasurableEquiv.apply_symm_apply]
  have : (AddCircle.measurableEquivIoc (2 * π) 0).symm y = ((y : ℝ) : AddCircle (2 * π)) := rfl
  rw [this, AddCircle.toCircle_apply_mk]
  simp

theorem integral_mT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ ζ, f (ζ : Circle) ∂mT = Real.circleAverage f 0 1 := by
  rw [← map_toCircle, toCircle_emb.integral_map, AddCircle.integral_haarAddCircle, Real.circleAverage,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp [AddCircle.toCircle, circleMap]

theorem integrable_mT {E : Type*} [NormedAddCommGroup E] {f : Circle → E} (hf : Continuous f) :
    Integrable f mT := by
  simpa using hf.continuousOn.integrableOn_compact (μ := mT) isCompact_univ

/-- Power maps preserve the measure. -/
theorem pow_preserving {n : ℕ} (hn : 0 < n) : MeasurePreserving (fun ζ : Circle => ζ ^ n) mT mT := by
  refine (powMonoidHom n : Circle →* Circle).measurePreserving (continuous_pow n) ?_ rfl
  intro ζ
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  refine ⟨Circle.exp (t / n), ?_⟩
  simp only [powMonoidHom_apply]
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  congr 1; field_simp

theorem parseval (p : ℂ[X]) : ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 = ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂mT := by
  rw [sum_sq_norm_coeff_eq_circleAverage, ← integral_mT (fun z => ‖p.eval z‖ ^ 2)]

/-- For `0 < h ≤ 1` the mean of `h² / (h² + |1 - ζ|²)` is at most `h`. -/
theorem mean_bump_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ∫ ζ : Circle, h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2) ∂mT ≤ h := by
  set ρ : ℝ := 1 - h with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  -- `1 / |1 - ρ ζ|²` is a multiple of the real part of `(1 + ρ ζ) / (1 - ρ ζ)`
  set F : ℂ → ℂ := fun z => (1 + ρ * z) / (1 - ρ * z) with hF
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ρ * z ≠ 0 := by
    intro z hz h
    have : ‖(ρ : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0] at this
    nlinarith [norm_nonneg z]
  have hd : DiffContOnCl ℂ F (Metric.ball 0 |1|) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [abs_one, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
    have := hne z hz
    exact DifferentiableAt.differentiableWithinAt (by simp only [hF]; fun_prop (disch := assumption))
  have hmean := hd.circleAverage
  rw [← integral_mT] at hmean
  have hF0 : F 0 = 1 := by simp [hF]
  have hcont : Continuous fun ζ : Circle => F ζ := by
    simp only [hF]
    refine Continuous.div (by fun_prop) (by fun_prop) fun ζ => hne _ (by simp)
  have hre : ∫ ζ : Circle, (F ζ).re ∂mT = 1 := by
    have : ∫ ζ : Circle, (F ζ).re ∂mT = (∫ ζ : Circle, F ζ ∂mT).re :=
      integral_re (𝕜 := ℂ) (integrable_mT hcont)
    rw [this, hmean, hF0, Complex.one_re]
  have hpt : ∀ ζ : Circle, h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2) ≤ h * (F ζ).re := by
    intro ζ
    have hζ : ‖(ζ : ℂ)‖ ^ 2 = 1 := by simp
    set x := (ζ : ℂ).re
    set y := (ζ : ℂ).im
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      rw [← hζ, Complex.sq_norm, Complex.normSq_apply]; simp only [x, y]; ring
    have e1 : ‖1 - (ζ : ℂ)‖ ^ 2 = 2 - 2 * x := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]; change (1 - x) * (1 - x) + (0 - y) * (0 - y) = _
      nlinarith
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
    have e2 : (F ζ).re = (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * x) := by
      simp only [hF]
      rw [Complex.div_re, ← add_div]
      have : Complex.normSq (1 - ρ * (ζ : ℂ)) = 1 + ρ ^ 2 - 2 * ρ * x := by
        rw [Complex.normSq_apply]; simp; change (1 - ρ * x) * (1 - ρ * x) + ρ * y * (ρ * y) = _
        linear_combination ρ ^ 2 * hxy
      rw [this]
      congr 1
      simp
      change (1 + ρ * x) * (1 - ρ * x) - ρ * y * (ρ * y) = _
      linear_combination (- ρ ^ 2) * hxy
    rw [e1, e2, ← mul_div_assoc]
    have p1 : 0 < h ^ 2 + (2 - 2 * x) := by nlinarith [sq_pos_of_pos h0]
    have p2 : 0 < 1 + ρ ^ 2 - 2 * ρ * x := by nlinarith [mul_nonneg hρ0 (sub_nonneg.2 hx1)]
    rw [div_le_div_iff₀ p1 p2]
    have : 1 + ρ ^ 2 - 2 * ρ * x = h ^ 2 + (1 - h) * (2 - 2 * x) := by rw [hρ]; ring
    rw [this]
    have h3 : h * (1 - ρ ^ 2) = h ^ 2 * (2 - h) := by rw [hρ]; ring
    rw [h3]
    have : h ^ 2 + (1 - h) * (2 - 2 * x) ≤ (2 - h) * (h ^ 2 + (2 - 2 * x)) := by nlinarith
    nlinarith [sq_nonneg h]
  calc _ ≤ ∫ ζ : Circle, h * (F ζ).re ∂mT := by
        refine integral_mono (integrable_mT ?_) (integrable_mT ?_) hpt
        · refine Continuous.div (by fun_prop) (by fun_prop) fun ζ => by positivity
        · exact continuous_const.mul (Complex.continuous_re.comp hcont)
    _ = h := by rw [integral_const_mul, hre, mul_one]

/-- The set of points at distance less than `h` from `1` has measure at most `2h`. -/
theorem measure_near_one {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    mT.real {ζ : Circle | ‖1 - (ζ : ℂ)‖ < h} ≤ 2 * h := by
  have hi : Integrable (fun ζ : Circle => h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2)) mT :=
    integrable_mT (Continuous.div (by fun_prop) (by fun_prop) fun ζ => by positivity)
  have := mul_meas_ge_le_integral_of_nonneg (μ := mT)
    (Eventually.of_forall fun ζ : Circle => by positivity) hi (1 / 2)
  have h2 : mT.real {ζ : Circle | ‖1 - (ζ : ℂ)‖ < h} ≤
      mT.real {ζ : Circle | 1 / 2 ≤ h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2)} := by
    refine measureReal_mono fun ζ hζ => ?_
    simp only [mem_ofPred_eq] at hζ ⊢
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [norm_nonneg (1 - (ζ : ℂ))]
  linarith [mean_bump_le h0 h1]

/-- Trigonometric polynomials `ζ ^ (-d) * Q ζ` are uniformly dense in `C(Circle, ℂ)`. -/
theorem exists_trig_near (c : C(Circle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (Q : ℂ[X]), Q.natDegree ≤ 2 * d ∧
      ∀ ζ : Circle, ‖((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - c ζ‖ < ε := by
  have key : ∀ f ∈ Submodule.span ℂ (range (fourier (T := 2 * π))), ∃ (d : ℕ) (Q : ℂ[X]),
      ∀ x, f x = ((AddCircle.toCircle x : ℂ) ^ d)⁻¹ * Q.eval (AddCircle.toCircle x : ℂ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      refine ⟨n.natAbs, X ^ (n + n.natAbs).toNat, fun x => ?_⟩
      rw [fourier_apply, AddCircle.toCircle_zsmul, eval_pow, eval_X, Circle.coe_zpow,
        ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Circle.coe_ne_zero _)]
      congr 1; omega
    | zero => exact ⟨0, 0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨d, Q, hQ⟩ := hf
      obtain ⟨e, R, hR⟩ := hg
      refine ⟨d + e, Q * X ^ e + R * X ^ d, fun x => ?_⟩
      have := Circle.coe_ne_zero (AddCircle.toCircle x)
      simp only [ContinuousMap.add_apply, hQ, hR, eval_add, eval_mul, eval_pow, eval_X]
      field_simp
      ring
    | smul a f _ hf =>
      obtain ⟨d, Q, hQ⟩ := hf
      exact ⟨d, C a * Q, fun x => by simp [hQ]; ring⟩
  let e := AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne'
  let c' : C(AddCircle (2 * π), ℂ) := c.comp ⟨e, e.continuous⟩
  have hc' : c' ∈ closure (Submodule.span ℂ (range (fourier (T := 2 * π))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
  obtain ⟨f, hf, hfc⟩ := Metric.mem_closure_iff.1 hc' ε hε
  obtain ⟨d, Q, hQ⟩ := key f hf
  refine ⟨d + Q.natDegree, X ^ Q.natDegree * Q, ?_, fun ζ => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega
  · obtain ⟨x, rfl⟩ := e.surjective ζ
    have h1 := (ContinuousMap.dist_lt_iff hε).1 hfc x
    rw [dist_comm, dist_eq_norm, hQ] at h1
    have h2 : c' x = c (e x) := rfl
    rw [h2] at h1
    rw [show e x = AddCircle.toCircle x from AddCircle.homeomorphCircle_apply _ x] at h1 ⊢
    convert h1 using 3
    have := Circle.coe_ne_zero (AddCircle.toCircle x)
    simp only [eval_mul, eval_pow, eval_X]
    field_simp
    ring

/-- Every measurable function on the circle can be approximated in measure by trigonometric
polynomials. -/
theorem exists_trig_near_measure {g : Circle → ℂ} (hg : AEMeasurable g mT) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (Q : ℂ[X]), Q.natDegree ≤ 2 * d ∧
      mT {ζ | ε < ‖((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - g ζ‖} ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  have hsm := hg.measurable_mk.stronglyMeasurable
  have ht : TendstoInMeasure mT (fun n => ⇑(hsm.approx n)) atTop g := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hsm.approx n).aestronglyMeasurable) ?_
    filter_upwards [hg.ae_eq_mk] with ζ hζ
    rw [hζ]; exact hsm.tendsto_approx ζ
  have h1 := (ht (ENNReal.ofReal (ε / 3)) (by simpa using hε3)).eventually_lt_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) by simpa using hε)
  obtain ⟨n, hn⟩ := h1.exists
  set s := hsm.approx n
  obtain ⟨c, hc, -⟩ := (s.memLp_of_isFiniteMeasure 1 mT).exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (ε := ENNReal.ofReal (ε / 3 * (ε / 2))) (by simpa using by positivity)
  obtain ⟨d, Q, hQ, hQc⟩ := exists_trig_near c.toContinuousMap hε3
  refine ⟨d, Q, hQ, ?_⟩
  have hm : mT {ζ | ENNReal.ofReal (ε / 3) ≤ ‖(⇑s - ⇑c) ζ‖ₑ} ≤ ENNReal.ofReal (ε / 2) := by
    have := meas_ge_le_mul_pow_eLpNorm_enorm (f := ⇑s - ⇑c) mT one_ne_zero ENNReal.one_ne_top
      (show ENNReal.ofReal (ε / 3) ≠ 0 by simpa using hε3) (fun h => absurd h (by simp))
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at this
    refine this.trans ((mul_le_mul_right hc _).trans ?_)
    rw [ENNReal.ofReal_mul hε3.le, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hε3) (by simp),
      one_mul]
  calc _ ≤ mT ({ζ | ENNReal.ofReal (ε / 3) ≤ edist (s ζ) (g ζ)} ∪
        {ζ | ENNReal.ofReal (ε / 3) ≤ ‖(⇑s - ⇑c) ζ‖ₑ}) := by
        refine measure_mono fun ζ hζ => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_le, Pi.sub_apply] at hcon hζ
        obtain ⟨a1, a2⟩ := hcon
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε3, dist_eq_norm] at a1
        rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε3] at a2
        have a3 := hQc ζ
        change ‖_ - c ζ‖ < _ at a3
        have : ((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - g ζ =
          (((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - c ζ) - (s ζ - c ζ) + (s ζ - g ζ) := by ring
        rw [this] at hζ
        have b1 := norm_add_le ((((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - c ζ) - (s ζ - c ζ)) (s ζ - g ζ)
        have b2 := norm_sub_le (((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) - c ζ) (s ζ - c ζ)
        linarith
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add hn.le hm)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; simp

end

end RadialLimitsSmallCoefficients
