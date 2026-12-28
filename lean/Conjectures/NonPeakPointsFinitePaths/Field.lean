import Conjectures.NonPeakPointsFinitePaths.Algebra
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The vector field of a representing measure

For a measure `μ` that represents `x₀` this file studies the difference `cauchyDiff μ x₀` of the
Cauchy transforms of `μ` and of the unit mass at `x₀`, which is the function `h` of the paper, and
the vector field `X = conj h / 2`.

* `lintegral_field_le`: the integral of `|X|` is at most `2 √(area K / π)`;
* `integral_fderiv_field`: the divergence of `X` is `δ - μ` in the sense of distributions;
* `gleasonRel_of_cauchyDiff_ne_zero`: `h` vanishes outside the Gleason part of `x₀` (Lemma 4).
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal ComplexConjugate Real

namespace NonPeakPointsFinitePaths

/-! ### Two integrals in polar coordinates -/

/-- The radial derivative form of the fundamental solution. -/
lemma integral_fderiv_radial {ψ : ℂ → ℝ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) :
    ∫ z, fderiv ℝ ψ z (conj (z⁻¹)) = -(2 * π * ψ 0) := by
  have hD : Continuous (fderiv ℝ ψ) := h1.continuous_fderiv one_ne_zero
  rw [← Complex.integral_comp_polarCoord_symm]
  let e : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * Complex.I
  have he : Continuous e := by fun_prop
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => by
    simp [e]
  let F : ℝ × ℝ → ℝ := fun p => fderiv ℝ ψ (p.1 * e p.2) (e p.2)
  have hF : Continuous F := by
    refine Continuous.clm_apply (hD.comp ?_) (he.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp continuous_fst).mul (he.comp continuous_snd)
  have e1 : ∫ p in polarCoord.target, p.1 • fderiv ℝ ψ (Complex.polarCoord.symm p)
      (conj ((Complex.polarCoord.symm p)⁻¹)) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, F p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    have hz : Complex.polarCoord.symm p = p.1 * e p.2 := by simp [e]
    simp only [F]
    rw [hz, ← map_smul]
    congr 1
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_mul, hen, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hp0.le, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      Complex.real_smul]
    have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    push_cast
    field_simp
  rw [e1]
  obtain ⟨r, hr⟩ := h2.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ s θ, r < |s| → ψ (s * e θ) = 0 := fun s θ hs => by
    by_contra h
    have := hr (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff, norm_mul, hen, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hzero' : ∀ s θ, r < |s| → fderiv ℝ ψ (s * e θ) = 0 := fun s θ hs => by
    by_contra h
    have := hr (support_fderiv_subset ℝ h)
    rw [mem_closedBall_zero_iff, norm_mul, hen, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hint : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    have h3 : IntegrableOn F (Icc 0 (max r 0) ×ˢ Icc (-π) π) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h3.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hn⟩
    have hs' : r < |s| := by
      by_contra hcon
      exact hn ⟨⟨(mem_Ioi.1 hs).le, ((le_abs_self s).trans (not_lt.1 hcon)).trans (le_max_left _ _)⟩,
        Ioo_subset_Icc_self hθ⟩
    simp only [F, hzero' s θ hs', _root_.zero_apply]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact hint.swap)]
  have inner : ∀ θ, ∫ s in Ioi (0 : ℝ), F (s, θ) = -ψ 0 := fun θ => by
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ψ (s * e θ)) (F (s, θ)) s := fun s => by
      have h4 := ((h1.differentiable one_ne_zero) (s * e θ)).hasFDerivAt
      have h5 : HasDerivAt (fun s : ℝ => (s : ℂ) * e θ) (e θ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (e θ)
      exact h4.comp_hasDerivAt s h5
    have hev : ∀ᶠ s : ℝ in atTop, (0 : ℝ) = ψ (s * e θ) := by
      filter_upwards [eventually_gt_atTop r] with s hs
      exact (hzero s θ (hs.trans_le (le_abs_self s))).symm
    have hi : IntegrableOn (fun s => F (s, θ)) (Ioi 0) := by
      have hc : Continuous fun s => F (s, θ) := by fun_prop
      refine (hc.integrableOn_Icc (a := 0) (b := r)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
      rintro s ⟨hs, hn⟩
      have hs' : r < |s| := by
        by_contra hcon
        exact hn ⟨(mem_Ioi.1 hs).le, (le_abs_self s).trans (not_lt.1 hcon)⟩
      simp only [F, hzero' s θ hs', _root_.zero_apply]
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hder s) hi
      (tendsto_const_nhds.congr' hev)
    simpa using this
  simp only [Prod.swap, inner]
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal
    (by linarith [Real.pi_pos])]
  ring

/-- `∫ ∇φ · conj(1/(ζ - z)) dA(z) = 2 π φ(ζ)`: the fundamental solution of the Laplacian. -/
lemma integral_fderiv_kernel {φ : ℂ → ℝ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ) (ζ : ℂ) :
    ∫ z, fderiv ℝ φ z (conj ((ζ - z)⁻¹)) = 2 * π * φ ζ := by
  have h3 := integral_fderiv_radial (ψ := fun z => φ (z + ζ)) (h1.comp (by fun_prop))
    (h2.comp_homeomorph (Homeomorph.addRight ζ))
  rw [zero_add] at h3
  rw [← integral_add_right_eq_self (fun z => fderiv ℝ φ z (conj ((ζ - z)⁻¹))) ζ]
  rw [← neg_eq_iff_eq_neg.2 h3, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [fderiv_comp_add_right, ← map_neg]
  congr 1
  rw [← map_neg, ← inv_neg]
  congr 2; ring

/-- The integral of `1 / |z|` over a disc. -/
lemma lintegral_ball_inv (r : ℝ) (hr : 0 < r) (ζ : ℂ) :
    ∫⁻ z in Metric.ball ζ r, ‖z - ζ‖ₑ⁻¹ = ENNReal.ofReal (2 * π * r) := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_add_right_eq_self _ ζ, ← Complex.lintegral_comp_polarCoord_symm]
  have : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (Metric.ball ζ r).indicator
      (fun z => ‖z - ζ‖ₑ⁻¹) (Complex.polarCoord.symm p + ζ) =
      (Iio r ×ˢ (univ : Set ℝ)).indicator 1 p := fun p hp => by
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
    by_cases h : p.1 < r
    · rw [indicator_of_mem (by simpa [abs_of_pos hp0] using h), indicator_of_mem (by simpa using h),
        add_sub_cancel_right, ← ofReal_norm, hn, smul_eq_mul, ENNReal.mul_inv_cancel
          (by simpa using hp0) ENNReal.ofReal_ne_top]
      rfl
    · rw [indicator_of_notMem (by simpa [abs_of_pos hp0] using h), indicator_of_notMem (by simpa using h),
        smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet this, lintegral_indicator_one
    (measurableSet_Iio.prod MeasurableSet.univ), Measure.restrict_apply
    (measurableSet_Iio.prod MeasurableSet.univ)]
  have h2 : (Iio r ×ˢ (univ : Set ℝ)) ∩ polarCoord.target = Ioo 0 r ×ˢ Ioo (-π) π := by
    ext p; simp [polarCoord]; tauto
  rw [h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Among the sets of given area the disc has the largest integral of `1 / |z - ζ|`. -/
lemma setLIntegral_inv_le {S : Set ℂ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (ζ : ℂ) :
    ∫⁻ z in S, ‖z - ζ‖ₑ⁻¹ ≤ ENNReal.ofReal (2 * π * √(volume.real S / π)) := by
  rcases eq_or_ne (volume S) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]; exact zero_le
  have ha : 0 < volume.real S := ENNReal.toReal_pos h0 hf
  set r := √(volume.real S / π) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos ha Real.pi_pos)
  set D := Metric.ball ζ r with hD
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hvD : volume D = volume S := by
    rw [hD, Complex.volume_ball, ← ENNReal.ofReal_toReal hf, ← measureReal_def,
      ← ENNReal.ofReal_pow hr.le, hrdef, Real.sq_sqrt (div_pos ha Real.pi_pos).le,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul
        (div_pos ha Real.pi_pos).le, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hdiff : volume (S \ D) = volume (D \ S) := by
    have h1 := measure_inter_add_sdiff (μ := volume) S hDm
    have h2 := measure_inter_add_sdiff (μ := volume) D hS
    rw [hvD, ← h1, inter_comm D S] at h2
    exact ((ENNReal.add_right_inj (measure_ne_top_of_subset inter_subset_left hf)).1 h2).symm
  set c := (ENNReal.ofReal r)⁻¹
  have hout : ∀ z ∉ D, ‖z - ζ‖ₑ⁻¹ ≤ c := fun z hz => by
    rw [ENNReal.inv_le_inv, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [hD, dist_eq_norm] using hz
  have hin : ∀ z ∈ D, c ≤ ‖z - ζ‖ₑ⁻¹ := fun z hz => by
    rw [ENNReal.inv_le_inv, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ‖z - ζ‖ < r := by simpa [hD, dist_eq_norm] using hz
    exact this.le
  calc ∫⁻ z in S, ‖z - ζ‖ₑ⁻¹
      = (∫⁻ z in S ∩ D, ‖z - ζ‖ₑ⁻¹) + (∫⁻ z in S \ D, ‖z - ζ‖ₑ⁻¹) :=
        (lintegral_inter_add_sdiff _ S hDm).symm
    _ ≤ (∫⁻ z in S ∩ D, ‖z - ζ‖ₑ⁻¹) + (∫⁻ _ in S \ D, c) := by
        gcongr 1
        exact setLIntegral_mono' (hS.diff hDm) fun z hz => hout z hz.2
    _ = (∫⁻ z in D ∩ S, ‖z - ζ‖ₑ⁻¹) + (∫⁻ _ in D \ S, c) := by
        rw [setLIntegral_const, setLIntegral_const, hdiff, inter_comm]
    _ ≤ (∫⁻ z in D ∩ S, ‖z - ζ‖ₑ⁻¹) + (∫⁻ z in D \ S, ‖z - ζ‖ₑ⁻¹) := by
        gcongr 1
        exact setLIntegral_mono' (hDm.diff hS) fun z hz => hin z hz.1
    _ = ∫⁻ z in D, ‖z - ζ‖ₑ⁻¹ := lintegral_inter_add_sdiff _ D hS
    _ = _ := lintegral_ball_inv r hr ζ

/-! ### The difference of the Cauchy transforms -/

variable {K : Set ℂ}

open Classical in
/-- The function `h` of the paper: at the points `z ≠ x₀` with `∫ |ζ - z|⁻¹ dμ(ζ) < ∞` it is
`π⁻¹ (∫ (ζ - z)⁻¹ dμ(ζ) - (x₀ - z)⁻¹)`, and at the other points it is `0`. -/
noncomputable def cauchyDiff (μ : Measure K) (x₀ : K) (z : ℂ) : ℂ :=
  if ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ < ⊤ ∧ z ≠ x₀ then
    (π : ℂ)⁻¹ * (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹) else 0

/-- The vector field `X = (h₁, -h₂) / 2`, where `h = h₁ + i h₂`. -/
noncomputable def field (μ : Measure K) (x₀ : K) (z : ℂ) : ℂ := conj (cauchyDiff μ x₀ z) / 2

lemma norm_field (μ : Measure K) (x₀ : K) (z : ℂ) :
    ‖field μ x₀ z‖ₑ = ‖cauchyDiff μ x₀ z‖ₑ / 2 := by
  rw [field, ← ofReal_norm, ← ofReal_norm, norm_div, Complex.norm_conj, Complex.norm_ofNat,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]

lemma measurable_kernel : Measurable fun p : ℂ × K => ((p.2 : ℂ) - p.1)⁻¹ := by fun_prop

lemma measurable_enorm_kernel : Measurable fun p : ℂ × K => ‖(p.2 : ℂ) - p.1‖ₑ⁻¹ := by fun_prop

lemma enorm_kernel_le (z : ℂ) (ζ : K) : ‖((ζ : ℂ) - z)⁻¹‖ₑ ≤ ‖(ζ : ℂ) - z‖ₑ⁻¹ := by
  by_cases h : (ζ : ℂ) - z = 0
  · simp [h]
  · rw [enorm_inv h]

/-- If `∫ |ζ - z|⁻¹ dμ(ζ)` is finite, then the Cauchy kernel is integrable and `z` has no mass. -/
lemma integrable_kernel {μ : Measure K} {z : ℂ} (h : ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ < ⊤) :
    Integrable (fun ζ : K => ((ζ : ℂ) - z)⁻¹) μ ∧ ∀ᵐ ζ : K ∂μ, (ζ : ℂ) ≠ z := by
  refine ⟨⟨(by fun_prop : Measurable fun ζ : K => ((ζ : ℂ) - z)⁻¹).aestronglyMeasurable,
    (lintegral_mono fun ζ => enorm_kernel_le z ζ).trans_lt h⟩, ?_⟩
  filter_upwards [ae_lt_top (by fun_prop) h.ne] with ζ hζ hz
  simp [hz] at hζ

lemma measurable_cauchyDiff (μ : Measure K) [IsFiniteMeasure μ] (x₀ : K) :
    Measurable (cauchyDiff μ x₀) := by
  have h1 : MeasurableSet {z : ℂ | ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ < ⊤ ∧ z ≠ x₀} :=
    (measurableSet_lt (Measurable.lintegral_prod_right' (ν := μ) measurable_enorm_kernel)
      measurable_const).inter (measurableSet_singleton _).compl
  refine Measurable.ite h1 ?_ measurable_const
  have h2 : Measurable fun z : ℂ => ∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ :=
    (measurable_kernel.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  fun_prop

lemma measurable_field (μ : Measure K) [IsFiniteMeasure μ] (x₀ : K) : Measurable (field μ x₀) := by
  have := measurable_cauchyDiff μ x₀
  exact (Complex.continuous_conj.measurable.comp this).div_const 2

/-- `h` vanishes outside `K`. -/
lemma cauchyDiff_eq_zero_of_notMem [CompactSpace K] {μ : Measure K} {x₀ : K}
    (h : Represents μ x₀) {z : ℂ} (hz : z ∉ K) : cauchyDiff μ x₀ z = 0 := by
  have hne : ∀ ζ : K, (ζ : ℂ) - z ≠ 0 := fun ζ h0 => hz (sub_eq_zero.1 h0 ▸ ζ.2)
  let f : C(K, ℂ) := ⟨fun ζ => ((ζ : ℂ) - z)⁻¹,
    (continuous_subtype_val.sub continuous_const).inv₀ hne⟩
  have hf : f ∈ R K := rational_mem_R 1 (X - C z)
    (fun ζ hζ => by simpa using hne ⟨ζ, hζ⟩) (fun ζ => by simp [f])
  have := h f hf
  change ∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ = ((x₀ : ℂ) - z)⁻¹ at this
  rw [cauchyDiff, this, sub_self, mul_zero, ite_self]

lemma lintegral_kernel_le (μ : Measure K) [IsProbabilityMeasure μ] {S : Set ℂ}
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    ∫⁻ z in S, ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ ≤
      ENNReal.ofReal (2 * π * √(volume.real S / π)) := by
  rw [lintegral_lintegral_swap measurable_enorm_kernel.aemeasurable]
  calc _ ≤ ∫⁻ _ : K, ENNReal.ofReal (2 * π * √(volume.real S / π)) ∂μ := by
        refine lintegral_mono fun ζ => ?_
        simp_rw [enorm_sub_rev (ζ : ℂ)]
        exact setLIntegral_inv_le hS hf ζ
    _ = _ := by simp

/-- For almost every `z` the integral in the definition of `h` converges. -/
lemma ae_kernel_lt_top (μ : Measure K) [IsProbabilityMeasure μ] :
    ∀ᵐ z : ℂ, ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ < ⊤ := by
  have h1 : ∀ n : ℕ, ∀ᵐ z : ℂ, z ∈ Metric.ball (0 : ℂ) n →
      ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ < ⊤ := fun n => by
    have hm : MeasurableSet (Metric.ball (0 : ℂ) n) := Metric.isOpen_ball.measurableSet
    rw [← ae_restrict_iff' hm]
    exact ae_lt_top (Measurable.lintegral_prod_right' (ν := μ) measurable_enorm_kernel)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_kernel_le μ hm Metric.isBounded_ball.measure_lt_top.ne))
  filter_upwards [ae_all_iff.2 h1] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (by simpa using hn)

/-- The bound (2) of the paper. -/
lemma lintegral_cauchyDiff_le [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {x₀ : K}
    (h : Represents μ x₀) :
    ∫⁻ z, ‖cauchyDiff μ x₀ z‖ₑ ≤ ENNReal.ofReal (4 * √(volume.real K / π)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have hKm := hK.measurableSet
  have hKf := hK.measure_lt_top (μ := volume).ne
  have hr : 0 ≤ √(volume.real K / π) := Real.sqrt_nonneg _
  have h0 : ∀ z ∉ K, ‖cauchyDiff μ x₀ z‖ₑ = 0 := fun z hz => by
    rw [cauchyDiff_eq_zero_of_notMem h hz, enorm_zero]
  rw [← setLIntegral_eq_of_support_subset (s := K) (fun z hz => by
    by_contra hcon; exact hz (h0 z hcon))]
  have hx := lintegral_kernel_le (Measure.dirac x₀) hKm hKf
  have hμ := lintegral_kernel_le μ hKm hKf
  have hpt : ∀ z, ‖cauchyDiff μ x₀ z‖ₑ ≤ ENNReal.ofReal π⁻¹ *
      ((∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂μ) + ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂(Measure.dirac x₀)) := fun z => by
    rw [cauchyDiff]
    split_ifs with hz
    · rw [enorm_mul, lintegral_dirac]
      have : ‖(π : ℂ)⁻¹‖ₑ = ENNReal.ofReal π⁻¹ := by
        rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [this]
      gcongr
      exact enorm_sub_le.trans (add_le_add ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun ζ => enorm_kernel_le z ζ)) (enorm_kernel_le z x₀))
    · simp
  refine (lintegral_mono hpt).trans ?_
  have hm : ∀ ν : Measure K, IsProbabilityMeasure ν →
      Measurable fun z : ℂ => ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂ν := fun ν _ =>
    Measurable.lintegral_prod_right' (ν := ν) measurable_enorm_kernel
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm μ inferInstance)]
  refine (mul_le_mul_right (add_le_add hμ hx) _).trans (le_of_eq ?_)
  have := Real.pi_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp; ring

/-- The integral of `|X|` is at most `2 √(area K / π)`. -/
lemma lintegral_field_le [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {x₀ : K}
    (h : Represents μ x₀) :
    ∫⁻ z, ‖field μ x₀ z‖ₑ ≤ ENNReal.ofReal (2 * √(volume.real K / π)) := by
  simp_rw [norm_field, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (measurable_cauchyDiff μ x₀).enorm]
  refine (mul_le_mul_right (lintegral_cauchyDiff_le h) _).trans (le_of_eq ?_)
  rw [show (4 : ℝ) * √(volume.real K / π) = 2 * √(volume.real K / π) * 2 by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The equation `div X = δ - μ` in the sense of distributions. -/
lemma integral_fderiv_field (μ : Measure K) [IsProbabilityMeasure μ] (x₀ : K) {φ : ℂ → ℝ}
    (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ) :
    ∫ z, fderiv ℝ φ z (field μ x₀ z) = ∫ ζ : K, φ ζ ∂μ - φ x₀ := by
  have hD : Continuous (fderiv ℝ φ) := h1.continuous_fderiv one_ne_zero
  obtain ⟨c, hc⟩ := h2.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous hD
  let k : ℂ × K → ℝ := fun p => fderiv ℝ φ p.1 (conj (((p.2 : ℂ) - p.1)⁻¹))
  have hkm : ∀ ν : Measure K, IsProbabilityMeasure ν →
      Integrable k ((volume : Measure ℂ).prod ν) := fun ν _ => by
    have hm : Measurable k := by
      have h3 : Continuous fun q : ℂ × ℂ => fderiv ℝ φ q.1 q.2 :=
        (hD.comp continuous_fst).clm_apply continuous_snd
      exact h3.measurable.comp
        (measurable_fst.prodMk (Complex.continuous_conj.measurable.comp measurable_kernel))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    have hS : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
    have hb : ∀ z, ∫⁻ ζ : K, ‖k (z, ζ)‖ₑ ∂ν ≤ (tsupport φ).indicator
        (fun z => ENNReal.ofReal c * ∫⁻ ζ : K, ‖(ζ : ℂ) - z‖ₑ⁻¹ ∂ν) z := fun z => by
      by_cases hz : z ∈ tsupport φ
      · rw [indicator_of_mem hz, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun ζ => le_trans ?_ (mul_le_mul_right (enorm_kernel_le z ζ) _)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ((norm_nonneg _).trans (hc z))]
        refine ENNReal.ofReal_le_ofReal (((fderiv ℝ φ z).le_opNorm _).trans ?_)
        rw [Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)
      · have : fderiv ℝ φ z = 0 := by
          by_contra h
          exact hz (support_fderiv_subset ℝ h)
        simp [k, this]
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_kernel_le ν hS h2.isCompact.measure_lt_top.ne).trans_lt ENNReal.ofReal_lt_top)
  have hsw : ∀ ν : Measure K, IsProbabilityMeasure ν →
      ∫ z : ℂ, ∫ ζ : K, k (z, ζ) ∂ν = 2 * π * ∫ ζ : K, φ ζ ∂ν := fun ν _ => by
    rw [integral_integral_swap (hkm ν inferInstance), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ζ => integral_fderiv_kernel h1 h2 ζ)
  have hx := hsw (Measure.dirac x₀) inferInstance
  have hae : ∀ᵐ z : ℂ, fderiv ℝ φ z (field μ x₀ z) = (2 * π)⁻¹ *
      (∫ ζ : K, k (z, ζ) ∂μ - ∫ ζ : K, k (z, ζ) ∂(Measure.dirac x₀)) := by
    have : ∀ᵐ z : ℂ, z ≠ x₀ := by simp [ae_iff]
    filter_upwards [this, ae_kernel_lt_top μ] with z hz hi'
    have hi := (integrable_kernel hi').1
    have h3 : ∫ ζ : K, k (z, ζ) ∂μ = fderiv ℝ φ z (conj (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ)) :=
      ((fderiv ℝ φ z).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).integral_comp_comm hi
    rw [h3, integral_dirac]
    simp only [k]
    rw [← map_sub, ← map_sub, ← smul_eq_mul, ← map_smul]
    congr 1
    rw [field, cauchyDiff, ite_eq_left ⟨hi', hz⟩, map_mul, map_inv₀, Complex.conj_ofReal,
      Complex.real_smul]
    push_cast
    field_simp
  rw [integral_congr_ae hae, integral_const_mul, integral_sub (hkm μ inferInstance).integral_prod_left
    (hkm _ inferInstance).integral_prod_left, hsw μ inferInstance, hx, integral_dirac]
  have := Real.pi_pos
  field_simp

/-! ### Lemma 4 -/

/-- The measure `(ζ - z)⁻¹ (dμ - dδ)` acts on `R(K)` as a multiple of the evaluation at `z`. -/
lemma eval_eq_of_mem_R [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {x₀ : K}
    (h : Represents μ x₀) {z : K} (hi : Integrable (fun ζ : K => ((ζ : ℂ) - z)⁻¹) μ)
    (hz : (z : ℂ) ≠ x₀) (hμz : ∀ᵐ ζ : K ∂μ, (ζ : ℂ) ≠ z) {f : C(K, ℂ)} (hf : f ∈ R K) :
    ∫ ζ : K, f ζ * ((ζ : ℂ) - z)⁻¹ ∂μ - f x₀ * ((x₀ : ℂ) - z)⁻¹ =
      f z * (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹) := by
  have hint : ∀ f : C(K, ℂ), Integrable (fun ζ : K => f ζ * ((ζ : ℂ) - z)⁻¹) μ := fun f =>
    hi.bdd_mul (c := ‖f‖) f.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  have hcl : IsClosed {f : C(K, ℂ) | ∫ ζ : K, f ζ * ((ζ : ℂ) - z)⁻¹ ∂μ - f x₀ * ((x₀ : ℂ) - z)⁻¹ =
      f z * (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹)} := by
    have hev : ∀ w : K, Continuous fun f : C(K, ℂ) => f w := fun w =>
      ContinuousEvalConst.continuous_eval_const w
    refine isClosed_eq (Continuous.sub ?_ ((hev x₀).mul_const _)) ((hev z).mul_const _)
    refine (LipschitzWith.of_dist_le_mul (K := (∫ ζ : K, ‖((ζ : ℂ) - z)⁻¹‖ ∂μ).toNNReal)
      fun f g => ?_).continuous
    rw [Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _), dist_eq_norm,
      ← integral_sub (hint f) (hint g), dist_eq_norm, mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun ζ => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((f - g).norm_coe_le_norm ζ) (norm_nonneg _)
  refine closure_minimal (s := (rationalFunctions K : Set C(K, ℂ))) ?_ hcl hf
  rintro f ⟨p, q, hq, hfp⟩
  have hqz := hq z z.2
  obtain ⟨M, hM⟩ : (X - C (z : ℂ)) ∣ p * C (q.eval (z : ℂ)) - C (p.eval (z : ℂ)) * q :=
    dvd_iff_isRoot.2 (by simp [IsRoot])
  let g : C(K, ℂ) := ⟨fun ζ => M.eval (ζ : ℂ) / (q * C (q.eval (z : ℂ))).eval (ζ : ℂ), by
    refine Continuous.div₀ ?_ ?_ fun ζ => by simpa using ⟨hq ζ ζ.2, hqz⟩
    · exact M.continuous.comp continuous_subtype_val
    · exact (q * C (q.eval (z : ℂ))).continuous.comp continuous_subtype_val⟩
  have hg : g ∈ R K := rational_mem_R M (q * C (q.eval (z : ℂ)))
    (fun ζ hζ => by simpa using ⟨hq ζ hζ, hqz⟩) fun ζ => rfl
  have key : ∀ ζ : K, (ζ : ℂ) ≠ z →
      f ζ * ((ζ : ℂ) - z)⁻¹ = f z * ((ζ : ℂ) - z)⁻¹ + g ζ := fun ζ hζ => by
    have h1 := congrArg (eval (ζ : ℂ)) hM
    simp only [eval_sub, eval_mul, eval_C, eval_X] at h1
    have h2 := sub_ne_zero.2 hζ
    have h3 := hq ζ ζ.2
    have h4 : g ζ = eval (ζ : ℂ) M / (eval (ζ : ℂ) q * eval (z : ℂ) q) := by simp [g]
    rw [hfp, hfp, h4]
    field_simp
    linear_combination h1
  rw [mem_ofPred_eq, integral_congr_ae (hμz.mono key), integral_add (hi.const_mul _)
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, h g hg, key x₀ hz.symm]
  ring

/-- Points of the closed disc with real part near `-1` are near `-1`. -/
lemma tendsto_neg_one {w : ℕ → ℂ} (h1 : ∀ n, ‖w n‖ ≤ 1)
    (h : Tendsto (fun n => 1 + (w n).re) atTop (𝓝 0)) : Tendsto w atTop (𝓝 (-1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun n => √(2 * (1 + (w n).re))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (h.const_mul 2)
    rwa [mul_zero, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) h2
  have h3 : ‖w n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h1 n)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3 ⊢
  simp
  nlinarith

/-- **Lemma 4.** If `h(z) ≠ 0`, then `z` lies in the Gleason part of `x₀`. -/
theorem gleasonRel_of_cauchyDiff_ne_zero [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {x₀ : K} (h : Represents μ x₀) {z : ℂ} (hz : cauchyDiff μ x₀ z ≠ 0) :
    ∃ hzK : z ∈ K, GleasonRel x₀ ⟨z, hzK⟩ := by
  have hzK : z ∈ K := by
    by_contra hcon; exact hz (cauchyDiff_eq_zero_of_notMem h hcon)
  refine ⟨hzK, ?_⟩
  lift z to K using hzK
  rw [cauchyDiff] at hz
  split_ifs at hz with hc
  · obtain ⟨hi', hzx⟩ := hc
    obtain ⟨hi, hμz⟩ := integrable_kernel hi'
    have hne : ∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹ ≠ 0 := right_ne_zero_of_mul hz
    by_contra hcon
    replace hcon : ¬ GleasonRel z x₀ := fun h => hcon (gleasonRel_equivalence.symm h)
    choose f hf hf1 hfz hfx using fun n : ℕ =>
      exists_of_not_rel hcon (δ := (1 / 2 : ℝ) ^ n) (by positivity)
    -- `f n → -1` almost everywhere
    have hae : ∀ᵐ ζ ∂μ, Tendsto (fun n => f n ζ) atTop (𝓝 (-1)) := by
      have hnn : ∀ n ζ, 0 ≤ 1 + (f n ζ).re := fun n ζ => by
        have := (abs_le.1 ((Complex.abs_re_le_norm (f n ζ)).trans (hf1 n ζ))).1
        linarith
      have hcint : ∀ n, Integrable (fun ζ => f n ζ) μ := fun n =>
        (f n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle : ∀ n, ∫⁻ ζ, ENNReal.ofReal (1 + (f n ζ).re) ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ n := fun n => by
        have hr : Integrable (fun ζ => (f n ζ).re) μ := (hcint n).re
        have h2 : Integrable (fun ζ => 1 + (f n ζ).re) μ := (integrable_const 1).add hr
        rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall (hnn n)),
          integral_add (integrable_const 1) hr]
        have h3 : ∫ ζ, (f n ζ).re ∂μ = (f n x₀).re := by
          rw [← h (f n) (hf n)]
          exact Complex.reCLM.integral_comp_comm (hcint n)
        have h4 : (1 / 2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos two_pos]; simp
        rw [h4]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h3]
        have := hfx n
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        linarith
      have hm : ∀ n, Measurable fun ζ => ENNReal.ofReal (1 + (f n ζ).re) := fun n =>
        ENNReal.measurable_ofReal.comp
          (measurable_const.add (Complex.measurable_re.comp (f n).continuous.measurable))
      have htop : ∫⁻ ζ, ∑' n, ENNReal.ofReal (1 + (f n ζ).re) ∂μ ≠ ⊤ := by
        rw [lintegral_tsum fun n => (hm n).aemeasurable]
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
        rw [ENNReal.tsum_geometric]
        simp
      filter_upwards [ae_lt_top (Measurable.tsum hm) htop] with ζ hζ
      refine tendsto_neg_one (fun n => hf1 n ζ) ?_
      have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hζ.ne)
      refine h5.congr fun n => ?_
      exact ENNReal.toReal_ofReal (hnn n ζ)
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hx : Tendsto (fun n => f n x₀) atTop (𝓝 (-1)) := by
      refine tendsto_neg_one (fun n => hf1 n x₀) (squeeze_zero (fun n => ?_) (fun n => ?_) hpow)
      · have := (abs_le.1 ((Complex.abs_re_le_norm (f n x₀)).trans (hf1 n x₀))).1
        linarith
      · linarith [hfx n]
    have hI : Tendsto (fun n => ∫ ζ : K, f n ζ * ((ζ : ℂ) - z)⁻¹ ∂μ) atTop
        (𝓝 (∫ ζ : K, (-1) * ((ζ : ℂ) - z)⁻¹ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun ζ : K => ‖((ζ : ℂ) - z)⁻¹‖)
        (fun n => (f n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.norm
        (fun n => Eventually.of_forall fun ζ => ?_) (hae.mono fun ζ hζ => hζ.mul_const _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf1 n ζ)
    have hzl := (hI.sub (hx.mul_const (((x₀ : ℂ) - z)⁻¹))).congr
      fun n => eval_eq_of_mem_R h hi hzx hμz (hf n)
    have hzl2 := hzl.mul_const (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hne, mul_one] at hzl2
    rw [integral_const_mul, show (-1 * ∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - -1 * ((x₀ : ℂ) - z)⁻¹) =
      (-1) * (∫ ζ : K, ((ζ : ℂ) - z)⁻¹ ∂μ - ((x₀ : ℂ) - z)⁻¹) by ring, mul_assoc,
      mul_inv_cancel₀ hne, mul_one] at hzl2
    have h6 := (Complex.continuous_re.tendsto _).comp hzl2
    have h7 : (1 : ℝ) - 0 ≤ (-1 : ℂ).re :=
      le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hpow) h6 fun n => (hfz n).le
    norm_num at h7
  · exact absurd rfl hz

end NonPeakPointsFinitePaths
