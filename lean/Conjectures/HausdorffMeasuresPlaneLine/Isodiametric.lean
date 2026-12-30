import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The isodiametric inequality in the plane

A planar set of diameter `d` has area at most `π d² / 4`. The proof uses polar coordinates about a
leftmost point of the closure and pairs orthogonal directions.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace HausdorffMeasuresPlaneLine

/-- The radial integral of a planar set in the direction `θ`. -/
private noncomputable def rad (K : Set ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K.indicator 1 (Complex.polarCoord.symm (r, θ))

private theorem polar_re (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
  rw [Complex.polarCoord_symm_apply, Complex.re_ofReal_mul]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem polar_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
  rw [Complex.polarCoord_symm_apply, Complex.im_ofReal_mul]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem measurable_polar : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

private theorem measurable_rad {K : Set ℂ} (hK : MeasurableSet K) : Measurable (rad K) := by
  have : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.2 * K.indicator 1 (Complex.polarCoord.symm (p.2, p.1)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul
      ((measurable_one.indicator hK).comp (measurable_polar.comp measurable_swap))
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
      ENNReal.ofReal p.2 * K.indicator 1 (Complex.polarCoord.symm (p.2, p.1))) this

private theorem volume_eq_rad {K : Set ℂ} (hK : MeasurableSet K) :
    volume K = ∫⁻ θ in Ioo (-π) π, rad K θ := by
  rw [← lintegral_indicator_one hK, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm]
  · rfl
  · refine Measurable.aemeasurable ?_
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul
      ((measurable_one.indicator hK).comp measurable_polar)

private theorem rad_le {K : Set ℂ} {θ R : ℝ} (hR : 0 ≤ R)
    (h : ∀ r > 0, Complex.polarCoord.symm (r, θ) ∈ K → r ≤ R) :
    rad K θ ≤ ENNReal.ofReal (R ^ 2 / 2) := by
  have h1 : rad K θ ≤ ∫⁻ r in Ioc 0 R, ENNReal.ofReal r := by
    rw [rad, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun r => ?_
    by_cases hr : 0 < r
    · by_cases hK : Complex.polarCoord.symm (r, θ) ∈ K
      · have : r ∈ Ioc 0 R := ⟨hr, h r hr hK⟩
        rw [indicator_of_mem (show r ∈ Ioi 0 from hr), indicator_of_mem this, indicator_of_mem hK]
        simp
      · rw [indicator_of_mem (show r ∈ Ioi 0 from hr), indicator_of_notMem hK]; simp
    · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr)]; simp
  refine h1.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hR]; simp
  · exact (continuous_id.integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => hr.1.le)

private theorem rad_pair {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∈ K) {d : ℝ} (θ : ℝ)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d) :
    rad K θ + rad K (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := by
  have key : ∀ φ : ℝ, ∃ R : ℝ, 0 ≤ R ∧ Complex.polarCoord.symm (R, φ) ∈ K ∧
      ∀ r > 0, Complex.polarCoord.symm (r, φ) ∈ K → r ≤ R := by
    intro φ
    have hc : Continuous fun r : ℝ => Complex.polarCoord.symm (r, φ) := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    have hcomp : IsCompact (Icc 0 C ∩ (fun r : ℝ => Complex.polarCoord.symm (r, φ)) ⁻¹' K) :=
      isCompact_Icc.inter_right (hK.isClosed.preimage hc)
    obtain ⟨R, hR, hmax⟩ := hcomp.exists_isMaxOn
      ⟨0, ⟨le_rfl, by simpa using hC 0 h0⟩, by simpa [Complex.polarCoord_symm_apply] using h0⟩
      continuousOn_id
    refine ⟨R, hR.1.1, hR.2, fun r hr hrK => hmax ⟨⟨hr.le, ?_⟩, hrK⟩⟩
    have := hC _ hrK
    rwa [Complex.norm_polarCoord_symm, abs_of_pos hr] at this
  obtain ⟨R, hR0, hRK, hR⟩ := key θ
  obtain ⟨T, hT0, hTK, hT⟩ := key (θ + π / 2)
  refine (add_le_add (rad_le hR0 hR) (rad_le hT0 hT)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := hd _ hRK _ hTK
  have h2 : dist (Complex.polarCoord.symm (R, θ)) (Complex.polarCoord.symm (T, θ + π / 2)) ^ 2
      = R ^ 2 + T ^ 2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
    rw [polar_re, polar_re, polar_im, polar_im, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (R ^ 2 + T ^ 2) * Real.sin_sq_add_cos_sq θ
  have h3 := pow_le_pow_left₀ dist_nonneg h1 2
  rw [h2] at h3
  linarith

private theorem isodiam_aux {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∈ K)
    (hre : ∀ x ∈ K, 0 ≤ x.re) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d) :
    volume K ≤ ENNReal.ofReal (π / 4 * d ^ 2) := by
  have hm := measurable_rad hK.measurableSet
  have hpi := Real.pi_pos
  have hneg : ∀ θ ∈ Ioo (-π) π, θ ∉ Icc (-(π / 2)) (π / 2) → rad K θ = 0 := by
    intro θ hθ hn
    have hcos : Real.cos θ < 0 := by
      by_cases h : θ ≤ π / 2
      · have : θ < -(π / 2) := not_le.1 fun h' => hn ⟨h', h⟩
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hθ.1])
      · exact Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith [hθ.2])
    rw [rad, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
    · simp
    · intro r hr
      have : Complex.polarCoord.symm (r, θ) ∉ K := fun h => by
        have := hre _ h
        rw [polar_re] at this
        nlinarith [mul_neg_of_pos_of_neg (show 0 < r from hr) hcos]
      simp only [indicator_of_notMem this, mul_zero]
  have hsub : Icc (-(π / 2)) (π / 2) ⊆ Ioo (-π) π := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : ∫⁻ θ in Ioo (-π) π, rad K θ = ∫⁻ θ in Icc (-(π / 2)) (π / 2), rad K θ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Icc]
    congr 1; ext θ
    by_cases h : θ ∈ Icc (-(π / 2)) (π / 2)
    · rw [indicator_of_mem h, indicator_of_mem (hsub h)]
    · rw [indicator_of_notMem h]
      by_cases h' : θ ∈ Ioo (-π) π
      · rw [indicator_of_mem h', hneg θ h' h]
      · rw [indicator_of_notMem h']
  have h2 : Icc (-(π / 2)) (π / 2) = Ico (-(π / 2)) 0 ∪ Icc 0 (π / 2) :=
    (Ico_union_Icc_eq_Icc (by linarith) (by linarith)).symm
  have h3 : ∫⁻ θ in Icc 0 (π / 2), rad K θ = ∫⁻ θ in Icc (-(π / 2)) 0, rad K (θ + π / 2) := by
    have := (measurePreserving_add_right volume (π / 2)).setLIntegral_comp_preimage
      (measurableSet_Icc (a := 0) (b := π / 2)) hm
    rw [← this]
    congr 2
    ext x; simp
  rw [volume_eq_rad hK.measurableSet, h1, h2,
    lintegral_union measurableSet_Icc (by
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.2 hx'.1)),
    h3, restrict_Ico_eq_restrict_Icc, ← lintegral_add_left hm]
  calc _ ≤ ∫⁻ _ in Icc (-(π / 2)) 0, ENNReal.ofReal (d ^ 2 / 2) :=
        lintegral_mono fun θ => rad_pair hK h0 θ hd
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **The isodiametric inequality** in the plane, for arbitrary sets and outer measure. -/
theorem isodiametric (V : Set ℂ) {d : ℝ} (hd : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ d) :
    volume V ≤ ENNReal.ofReal (π / 4 * d ^ 2) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp
  have hb : Bornology.IsBounded V := isBounded_iff.2 ⟨d, fun x hx y hy => hd x hx y hy⟩
  have hc : IsCompact (closure V) := hb.isCompact_closure
  have hd0 : 0 ≤ d := by obtain ⟨x, hx⟩ := hne; simpa using hd x hx x hx
  have hd' : ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y ≤ d := fun x hx y hy =>
    (dist_le_diam_of_mem hb.closure hx hy).trans (by
      rw [diam_closure]; exact diam_le_of_forall_dist_le hd0 hd)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne.closure Complex.continuous_re.continuousOn
  have h1 : volume ((fun x => x + p) ⁻¹' closure V) = volume (closure V) :=
    measure_preimage_add_right _ _ _
  refine (measure_mono subset_closure).trans (h1.symm.le.trans ?_)
  refine isodiam_aux ?_ (by simpa using hp) (fun x hx => ?_) (fun x hx y hy => ?_)
  · exact (Homeomorph.addRight p).isCompact_preimage.2 hc
  · have := hmin hx
    simpa using this
  · have := hd' _ hx _ hy
    simpa using this

end HausdorffMeasuresPlaneLine
