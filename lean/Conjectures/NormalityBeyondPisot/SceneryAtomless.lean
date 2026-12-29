import Conjectures.NormalityBeyondPisot.SceneryJoint
import Conjectures.NormalityBeyondPisot.SceneryFlow

/-!
# Atoms generate the trivial distribution

The sceneries at an atom converge to the point mass at `0`. A measure that generates a nontrivial
distribution is therefore atomless.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- Laws whose mass at `0` tends to one converge to the point mass. -/
lemma tendsto_pointScene {l : Filter ℝ} {θ : ℝ → Scene}
    (h : Tendsto (fun u => (θ u : Measure (Icc (-1 : ℝ) 1)).real {origin}) l (𝓝 1)) :
    Tendsto θ l (𝓝 pointScene) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have hb : ∀ u, |∫ q, g q ∂(θ u : Measure (Icc (-1 : ℝ) 1)) - ∫ q, g q ∂(pointScene : Measure (Icc (-1 : ℝ) 1))|
      ≤ 2 * ‖g‖ * (1 - (θ u : Measure (Icc (-1 : ℝ) 1)).real {origin}) := fun u => by
    refine integral_sub_le_of_tv (fun A hA => ?_) g.continuous.measurable fun q => g.norm_coe_le_norm q
    have e : (pointScene : Measure (Icc (-1 : ℝ) 1)) = Measure.dirac origin := rfl
    have h1 : (θ u : Measure (Icc (-1 : ℝ) 1)).real A ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ (θ u : Measure (Icc (-1 : ℝ) 1)).real A := measureReal_nonneg
    rw [e, measureReal_def (Measure.dirac origin), Measure.dirac_apply' _ hA]
    by_cases ho : origin ∈ A
    · have h2 := measureReal_mono (μ := (θ u : Measure (Icc (-1 : ℝ) 1))) (singleton_subset_iff.2 ho) (measure_ne_top _ _)
      rw [indicator_of_mem ho, Pi.one_apply, ENNReal.toReal_one, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have h2 := measureReal_mono (μ := (θ u : Measure (Icc (-1 : ℝ) 1))) (s₁ := A) (s₂ := {origin}ᶜ)
        (fun q hq hq' => ho (hq' ▸ hq)) (measure_ne_top _ _)
      rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at h2
      rw [indicator_of_notMem ho, ENNReal.toReal_zero, sub_zero, abs_of_nonneg h0]
      exact h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun u => norm_nonneg _) hb ?_
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (2 * ‖g‖)
  simpa using h2

/-- The sceneries at an atom. -/
lemma tendsto_scene_atom {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {x : ℝ} (hx : μ {x} ≠ 0) :
    Tendsto (scene μ x) atTop (𝓝 pointScene) := by
  have hfin : ∀ u, μ (ball x u) ≠ ∞ := fun u => isCompact_Icc.measure_lt_top.ne
  have hsub : ∀ u, {x} ⊆ ball x u := fun u => singleton_subset_iff.2 (mem_ball.2 (by simp))
  have hpos : ∀ u, μ (ball x u) ≠ 0 := fun u h => hx (measure_mono_null (hsub u) h)
  have hlim : Tendsto (fun u => μ (ball x u)) atTop (𝓝 (μ {x})) := by
    have hanti : Antitone (ball x) := fun u v huv => by
      have := ball_mono (x := x) (u := u) (w := v - u) (by linarith)
      rwa [add_sub_cancel] at this
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := ball x)
      (fun u => (measurableSet_ball x u).nullMeasurableSet) hanti ⟨0, hfin 0⟩
    have e : ⋂ u, ball x u = {x} := by
      refine Subset.antisymm (fun v hv => ?_) (subset_iInter hsub)
      by_contra hne
      have hd : 0 < |v - x| := abs_pos.2 (sub_ne_zero.2 hne)
      have h2 := mem_ball.1 (mem_iInter.1 hv (log (2 / |v - x|)))
      rw [abs_mul, abs_of_pos (exp_pos _), exp_log (by positivity), div_mul_cancel₀ _ hd.ne'] at h2
      norm_num at h2
    rwa [e] at h1
  refine tendsto_pointScene ?_
  have hfx : μ {x} ≠ ∞ := measure_ne_top_of_subset (hsub 0) (hfin 0)
  have h1 : Tendsto (fun u => (μ (ball x u)).toReal⁻¹ * (μ {x}).toReal) atTop (𝓝 1) := by
    have h2 := (((ENNReal.tendsto_toReal hfx).comp hlim).inv₀ (ENNReal.toReal_ne_zero.2 ⟨hx, hfx⟩)).mul_const
      (μ {x}).toReal
    rwa [inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hx, hfx⟩)] at h2
  refine h1.congr fun u => ?_
  have hm : Measurable fun v : ℝ => exp u * (v - x) := by fun_prop
  have h3 : onLine (scene μ x u) {0} = (μ (ball x u))⁻¹ * μ {x} := by
    have e : (fun v : ℝ => exp u * (v - x)) ⁻¹' {0} = {x} := by
      ext v
      simp [(exp_pos u).ne', sub_eq_zero]
    rw [onLine_scene (hpos u) (hfin u), Measure.smul_apply, Measure.map_apply hm (measurableSet_singleton _), e,
      Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (hsub u), smul_eq_mul]
  have h4 : onLine (scene μ x u) {0} = (scene μ x u : Measure (Icc (-1 : ℝ) 1)) {origin} := by
    rw [onLine_apply, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    congr 1
    ext v
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]; rfl
  rw [measureReal_def, ← h4, h3, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Time averages of a convergent bounded function. -/
lemma tendsto_time_average {F : ℝ → ℝ} (hF : Measurable F) {C c : ℝ} (hC : ∀ u, |F u| ≤ C)
    (h : Tendsto F atTop (𝓝 c)) : Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, F u) atTop (𝓝 c) := by
  have h1 : Tendsto (fun T : ℝ => ∫ s in Ioc (0 : ℝ) 1, F (T * s)) atTop (𝓝 (∫ _ in Ioc (0 : ℝ) 1, c)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun T =>
      (hF.comp (measurable_const_mul T)).aestronglyMeasurable) (Eventually.of_forall fun T =>
      Eventually.of_forall fun s => hC _) (integrable_const _) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    exact h.comp (tendsto_id.atTop_mul_const hs.1)
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
    one_smul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F hT.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h2
  rw [← h2, intervalIntegral.integral_of_le zero_le_one]

/-- **A measure that generates a nontrivial distribution is atomless.** -/
theorem atomless_of_generates {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {Q : Measure Scene} [IsProbabilityMeasure Q]
    (hgen : Generates μ Q) (hQ : Q ≠ Measure.dirac pointScene) : NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  refine hQ (ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_)
  obtain ⟨y, hy, hyg⟩ := ((frequently_ae_mem_iff (μ := μ) (s := {x})).2 hx).and_eventually hgen |>.exists
  obtain rfl : y = x := hy
  have hm : Measurable fun u : ℝ => g (scene μ y u) :=
    g.continuous.measurable.comp ((measurable_scene μ).comp (measurable_const.prodMk measurable_id))
  rw [integral_dirac]
  exact tendsto_nhds_unique (hyg g) (tendsto_time_average hm (fun u => g.norm_coe_le_norm _)
    ((g.continuous.tendsto _).comp (tendsto_scene_atom hx)))

end NormalityBeyondPisot
