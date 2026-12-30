import Conjectures.FinelyOpenFinitePaths.Sweep
import Conjectures.FinelyOpenFinitePaths.Source

/-!
# Differences of Green potentials

If the Green potential of a probability measure `μ` is at most the Green function with pole `x` and
the two functions are equal near the boundary of the ball, then their difference `U` satisfies
`ΔU = μ - δ_x` in the sense of distributions.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ} {c x : Eu n} {r : ℝ}

lemma ae_ne' (hn : 1 ≤ n) (x : Eu n) : ∀ᵐ y : Eu n, y ≠ x :=
  ae_ne hn x volume Measure.AbsolutelyContinuous.rfl

lemma ae_toReal_green (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) :
    ∀ᵐ y ∂volume.restrict (ball c r), green c r x y ≠ ∞ ∧ (green c r x y).toReal = gr c r x y := by
  filter_upwards [ae_restrict_of_ae (ae_ne' (by omega) x), ae_restrict_mem measurableSet_ball]
    with y h1 h2
  rw [green_of_ne h1]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (gr_pos hn hr hx h2 h1).le⟩

lemma integrableOn_har (hr : 0 < r) (hx : x ∈ ball c r) :
    IntegrableOn (har c r x) (closedBall c r) :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall c r) fun _ hy =>
    (contDiffAt_har (refl_pos hr hx hy) 0).continuousAt.continuousWithinAt

lemma integrableOn_green (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) :
    IntegrableOn (fun y => (green c r x y).toReal) (ball c r) := by
  have h1 : IntegrableOn (gr c r x) (ball c r) :=
    (integrableOn_fundamental hn x isBounded_ball).sub
      ((integrableOn_har hr hx).mono_set ball_subset_closedBall)
  refine h1.congr ?_
  filter_upwards [ae_toReal_green hn hr hx] with y hy using hy.2.symm

lemma lintegral_green_ne_top (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) :
    ∫⁻ y in ball c r, green c r x y ≠ ∞ := by
  have h1 := (integrableOn_green hn hr hx).lintegral_lt_top
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) h1.ne
  filter_upwards [ae_toReal_green hn hr hx] with y hy using (ENNReal.ofReal_toReal hy.1).symm

/-- The Green function inverts the Laplacian. -/
lemma integral_green_mul_lap (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) {ψ : Eu n → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball c r) :
    ∫ y in ball c r, (green c r x y).toReal * Δ ψ y = -(kap n * ψ x) := by
  have hΔ : ∀ y ∉ tsupport ψ, Δ ψ y = 0 := fun y hy => by
    rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hy)).eq_of_nhds]
    exact congrFun laplacian_const y
  -- a smooth function that is equal to the harmonic part near the support
  obtain ⟨F, hF, -, -, hFe⟩ := exists_cutoff (k := 2) (Ω := {y | 0 < refl c r x y})
    (isOpen_lt continuous_const (contDiff_refl x (k := 0)).continuous)
    (f := har c r x) (fun y hy => contDiffAt_har hy 2) hr.le (fun y hy => refl_pos hr hx hy)
  have h1 : ∫ y, F y * Δ ψ y = 0 := by
    rw [integral_mul_lap_comm hF hψ hc, integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)]
    by_cases hy : y ∈ tsupport ψ
    · have hy' : y ∈ closedBall c r := ball_subset_closedBall (hs hy)
      simp only [Pi.zero_apply]
      rw [(laplacian_congr_nhds (hFe y hy')).eq_of_nhds, lap_har hr (refl_pos hr hx hy'), mul_zero]
    · simp only [Pi.zero_apply]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h2 := integral_fundamental_mul_lap hn x hψ hc
  have hΔc := continuous_lap hψ
  have hlc := hasCompactSupport_lap hc
  have h3 : Integrable fun y => F y * Δ ψ y :=
    (hF.continuous.mul hΔc).integrable_of_hasCompactSupport hlc.mul_left
  have h4 : Integrable fun y => fundamental (y - x) * Δ ψ y := by
    obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hlc
    have h5 : IntegrableOn (fun y => fundamental (y - x) * Δ ψ y) (ball c r) :=
      Integrable.mul_bdd (c := M) (integrableOn_fundamental hn x isBounded_ball)
        hΔc.aestronglyMeasurable (Eventually.of_forall hM)
    exact (integrableOn_iff_integrable_of_support_subset fun y hy => hs (by
      by_contra h6
      exact hy (by simp only [hΔ y h6, mul_zero]))).1 h5
  have h5 : ∫ y in ball c r, (green c r x y).toReal * Δ ψ y =
      ∫ y in ball c r, (fundamental (y - x) * Δ ψ y - F y * Δ ψ y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_toReal_green hn hr hx, ae_restrict_mem measurableSet_ball] with y hy hy'
    rw [hy.2, gr, (hFe y (ball_subset_closedBall hy')).eq_of_nhds]; ring
  rw [h5, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [hΔ y fun h => hy (hs h)]; ring, integral_sub h4 h3, h1, h2, sub_zero]

/-- **Differences of potentials.** -/
theorem isSource_of_potential (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) (hx : x ∈ ball c R)
    {μ : Measure (Eu n)} [IsProbabilityMeasure μ] (hμ : μ (closedBall c R)ᶜ = 0) {s : Eu n → ℝ≥0∞}
    (hs : ∀ y ∈ ball c (2 * R), ∫⁻ w, green c (2 * R) w y ∂μ = s y)
    (hle : ∀ y ∈ ball c (2 * R), s y ≤ green c (2 * R) x y)
    (heq : ∀ᵐ y, y ∈ ball c (2 * R) → y ∉ ball c R → s y = green c (2 * R) x y) :
    IsSource c R ((ball c R).indicator fun y => (green c (2 * R) x y - s y).toReal / kap n) μ x := by
  have hr : 0 < 2 * R := by positivity
  have hsub : ball c R ⊆ ball c (2 * R) := ball_subset_ball (by linarith)
  have hsub' : closedBall c R ⊆ ball c (2 * R) := closedBall_subset_ball (by linarith)
  have hx' := hsub hx
  have hk := kap_pos hn
  have hsm : AEMeasurable s (volume.restrict (ball c (2 * R))) := by
    have h1 : Measurable fun y => ∫⁻ w, green c (2 * R) w y ∂μ :=
      (measurable_green c (2 * R)).lintegral_prod_left'
    refine h1.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using hs y hy
  have hae : ∀ᵐ y ∂volume.restrict (ball c (2 * R)), s y ≠ ∞ ∧ green c (2 * R) x y ≠ ∞ ∧
      (green c (2 * R) x y - s y).toReal = (green c (2 * R) x y).toReal - (s y).toReal := by
    filter_upwards [ae_toReal_green hn hr hx', ae_restrict_mem measurableSet_ball] with y h1 h2
    exact ⟨ne_top_of_le_ne_top h1.1 (hle y h2), h1.1, ENNReal.toReal_sub_of_le (hle y h2) h1.1⟩
  have hsi : IntegrableOn (fun y => (s y).toReal) (ball c (2 * R)) := by
    refine integrable_toReal_of_lintegral_ne_top hsm (ne_top_of_le_ne_top
      (lintegral_green_ne_top hn hr hx') (setLIntegral_mono' measurableSet_ball hle))
  have hUi : IntegrableOn (fun y => (green c (2 * R) x y - s y).toReal) (ball c (2 * R)) :=
    ((integrableOn_green hn hr hx').sub hsi).congr (hae.mono fun y hy => hy.2.2.symm)
  refine ⟨hR, ?_, fun z => ?_, fun z hz => ?_, ball_subset_closedBall hx, fun ψ hψ hc => ?_⟩
  · exact (integrable_indicator_iff measurableSet_ball).2 ((hUi.mono_set hsub).div_const _)
  · exact indicator_nonneg (fun y _ => div_nonneg ENNReal.toReal_nonneg hk.le) z
  · exact indicator_of_notMem (fun h => hz (ball_subset_closedBall h)) _
  obtain ⟨F, hF, hFc, hFs, hFe⟩ := exists_cutoff (k := 2) (f := ψ) (isOpen_ball (x := c)
    (ε := 2 * R)) (fun y _ => (hψ 2).contDiffAt) hR.le hsub'
  obtain ⟨M, hM⟩ := (continuous_lap hF).bounded_above_of_compact_support (hasCompactSupport_lap hFc)
  have h1 : ∫ z, (ball c R).indicator (fun y => (green c (2 * R) x y - s y).toReal / kap n) z *
      Δ ψ z = (kap n)⁻¹ * ∫ y in ball c (2 * R), ((green c (2 * R) x y).toReal * Δ F y -
        (s y).toReal * Δ F y) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [heq, (ae_restrict_iff' measurableSet_ball).1 hae] with y h2 h3
    by_cases hy : y ∈ ball c R
    · rw [indicator_of_mem hy, indicator_of_mem (hsub hy), (h3 (hsub hy)).2.2,
        (laplacian_congr_nhds (hFe y (ball_subset_closedBall hy))).eq_of_nhds]
      ring
    · rw [indicator_of_notMem hy, zero_mul]
      by_cases hy' : y ∈ ball c (2 * R)
      · rw [indicator_of_mem hy', h2 hy' hy, sub_self, mul_zero]
      · rw [indicator_of_notMem hy']
  have hint : Integrable (Function.uncurry fun w y => (green c (2 * R) w y).toReal * Δ F y)
      (μ.prod (volume.restrict (ball c (2 * R)))) := by
    have hm : Measurable (Function.uncurry fun w y => (green c (2 * R) w y).toReal * Δ F y) :=
      (measurable_green c (2 * R)).ennreal_toReal.mul
        ((continuous_lap hF).measurable.comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    calc _ ≤ ∫⁻ q, green c (2 * R) q.1 q.2 * ENNReal.ofReal M
          ∂(μ.prod (volume.restrict (ball c (2 * R)))) := by
          refine lintegral_mono fun q => ?_
          simp only [Function.uncurry]
          rw [enorm_mul]
          refine mul_le_mul' ?_ ?_
          · rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _)
      _ = (∫⁻ y in ball c (2 * R), s y) * ENNReal.ofReal M := by
          rw [lintegral_mul_const _ (measurable_green c (2 * R)),
            lintegral_prod_symm' _ (measurable_green c (2 * R))]
          congr 1
          exact setLIntegral_congr_fun measurableSet_ball fun y hy => hs y hy
      _ < ∞ := ENNReal.mul_lt_top (lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball hle)
          (lintegral_green_ne_top hn hr hx').lt_top) ENNReal.ofReal_lt_top
  have hμ' : ∀ᵐ w ∂μ, w ∈ closedBall c R := by
    rw [ae_iff]; exact hμ
  have h2 : ∫ y in ball c (2 * R), (s y).toReal * Δ F y = -(kap n * ∫ w, ψ w ∂μ) := by
    have h3 : ∫ y in ball c (2 * R), (s y).toReal * Δ F y =
        ∫ y in ball c (2 * R), ∫ w, (green c (2 * R) w y).toReal * Δ F y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y h4 h5
      have h6 : Measurable fun w => green c (2 * R) w y :=
        (measurable_green c (2 * R)).comp measurable_prodMk_right
      rw [integral_mul_const, integral_toReal h6.aemeasurable (ae_lt_top h6 (by
        rw [hs y h5]; exact h4.1)), hs y h5]
    rw [h3, ← integral_integral_swap hint, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hμ'] with w hw
    rw [integral_green_mul_lap hn hr (hsub' hw) hF hFc hFs, (hFe w hw).eq_of_nhds]
  have hbd : ∀ {f : Eu n → ℝ}, IntegrableOn f (ball c (2 * R)) →
      IntegrableOn (fun y => f y * Δ F y) (ball c (2 * R)) := fun hf =>
    Integrable.mul_bdd (c := M) hf (continuous_lap hF).aestronglyMeasurable
      (Eventually.of_forall hM)
  rw [h1, integral_sub (hbd (integrableOn_green hn hr hx')) (hbd hsi), h2,
    integral_green_mul_lap hn hr hx' hF hFc hFs, (hFe x (ball_subset_closedBall hx)).eq_of_nhds]
  field_simp
  ring

end FinelyOpenFinitePaths
