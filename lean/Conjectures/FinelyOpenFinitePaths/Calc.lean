import Conjectures.FinelyOpenFinitePaths.Defs
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The mean value over balls and the Laplacian

For a twice continuously differentiable function the derivative in the radius of the mean value
over a ball is an integral of the Laplacian with a positive weight.  So the sign of the Laplacian
is equivalent to the mean value inequality.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Pointwise Gradient

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The standard basis vectors. -/
noncomputable def ev (i : Fin n) : Eu n := EuclideanSpace.single i 1

lemma inner_ev (z : Eu n) (i : Fin n) : inner ℝ z (ev i) = z i := by
  simp [ev, EuclideanSpace.inner_single_right]

lemma sum_ev (z : Eu n) : ∑ i, z i • (ev i : Eu n) = z := by
  ext j
  simp [ev, Pi.single_apply]

lemma clm_eq_sum (L : Eu n →L[ℝ] ℝ) (z : Eu n) : L z = ∑ i, z i * L (ev i) := by
  conv_lhs => rw [← sum_ev z]
  simp

lemma gradient_apply {f : Eu n → ℝ} (y : Eu n) (i : Fin n) :
    (∇ f y) i = fderiv ℝ f y (ev i) := by
  rw [← inner_ev, gradient, toDual_symm_apply]

/-- The Laplacian as the sum of the second partial derivatives. -/
lemma lap_eq_sum {f : Eu n → ℝ} {z : Eu n} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (ev i)) z (ev i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (by fun_prop)]
  simp [ev]

lemma continuous_lap {f : Eu n → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have : Δ f = fun z => ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (ev i)) z (ev i) :=
    funext fun z => lap_eq_sum hf.contDiffAt
  rw [this]
  exact continuous_finsetSum _ fun i _ => (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasCompactSupport_lap {f : Eu n → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  refine hc.mono' fun y hy => ?_
  by_contra h
  exact hy (by rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds]
               exact congrFun laplacian_const y)

/-- A function that is smooth near a closed ball agrees near the ball with a smooth function of
compact support. -/
lemma exists_cutoff {f : Eu n → ℝ} {Ω : Set (Eu n)} (hΩ : IsOpen Ω) {k : ℕ∞}
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ k f y) {z : Eu n} {r : ℝ} (hr : 0 ≤ r)
    (h : closedBall z r ⊆ Ω) :
    ∃ F : Eu n → ℝ, ContDiff ℝ k F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∧
      ∀ y ∈ closedBall z r, F =ᶠ[𝓝 y] f := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open hΩ h
  rw [cthickening_closedBall hδ.le hr] at hsub
  let χ : ContDiffBump z := ⟨r + δ / 2, r + δ, by positivity, by linarith⟩
  have hts : tsupport (fun y => χ y * f y) ⊆ closedBall z (r + δ) := by
    refine (tsupport_mul_subset_left).trans ?_
    rw [χ.tsupport_eq]
  have hts' : tsupport (fun y => χ y * f y) ⊆ Ω := hts.trans (by rwa [add_comm] at hsub)
  refine ⟨fun y => χ y * f y, ?_, ?_, hts', ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · exact χ.contDiffAt.mul (hf y hy)
    · have : (fun y => χ y * f y) =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h' => hy (hts' h')
      exact contDiffAt_const.congr_of_eventuallyEq this
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (r + δ))
      ((subset_tsupport _).trans hts)
  · intro y hy
    have : ball z (r + δ / 2) ∈ 𝓝 y := isOpen_ball.mem_nhds (by
      rw [mem_ball]; rw [mem_closedBall] at hy; linarith)
    filter_upwards [this] with w hw
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_mul]

/-- The weight `(1 - ‖y‖²)⁺ / 2`. -/
noncomputable def wt (y : Eu n) : ℝ := max ((1 - ‖y‖ ^ 2) / 2) 0

lemma wt_nonneg (y : Eu n) : 0 ≤ wt y := le_max_right _ _

lemma wt_pos {y : Eu n} (hy : ‖y‖ < 1) : 0 < wt y := by
  refine lt_max_of_lt_left ?_
  nlinarith [norm_nonneg y]

lemma wt_eq_zero {y : Eu n} (hy : 1 ≤ ‖y‖) : wt y = 0 := by
  refine max_eq_right ?_
  nlinarith

lemma continuous_wt : Continuous (wt : Eu n → ℝ) := by unfold wt; fun_prop

lemma hasCompactSupport_wt : HasCompactSupport (wt : Eu n → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => wt_eq_zero ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact hy.le

lemma lipschitz_wt : LipschitzWith 1 (wt : Eu n → ℝ) := by
  have key : ∀ a b : Eu n, ‖a‖ ≤ ‖b‖ → |wt a - wt b| ≤ ‖b‖ - ‖a‖ := by
    intro a b hab
    rcases le_total 1 ‖a‖ with ha | ha
    · rw [wt_eq_zero ha, wt_eq_zero (ha.trans hab)]
      simpa using hab
    rcases le_total 1 ‖b‖ with hb | hb
    · rw [wt_eq_zero hb, sub_zero, abs_of_nonneg (wt_nonneg _), wt, max_eq_left
        (by nlinarith [norm_nonneg a])]
      nlinarith [norm_nonneg a]
    · rw [wt, wt, max_eq_left (by nlinarith [norm_nonneg a]),
        max_eq_left (by nlinarith [norm_nonneg b]), abs_of_nonneg (by nlinarith [norm_nonneg a])]
      nlinarith [norm_nonneg a]
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · exact (key a b h).trans (by rw [norm_sub_rev]; exact norm_sub_norm_le b a)
  · rw [abs_sub_comm]; exact (key b a h).trans (norm_sub_norm_le a b)

lemma lineDeriv_wt (hn : 1 ≤ n) (i : Fin n) :
    ∀ᵐ y : Eu n, lineDeriv ℝ wt y (-ev i) = (closedBall (0 : Eu n) 1).indicator (fun y => y i) y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : ∀ᵐ y : Eu n, y ∉ sphere (0 : Eu n) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume _ _)
  filter_upwards [h0] with y hy
  rw [mem_sphere_zero_iff_norm] at hy
  rcases lt_or_gt_of_ne hy with h | h
  · rw [indicator_of_mem (by simpa using h.le)]
    have e : (wt : Eu n → ℝ) =ᶠ[𝓝 y] fun y => (1 - ‖y‖ ^ 2) / 2 := by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball (0 : Eu n) 1 by simpa using h)] with w hw
      rw [mem_ball_zero_iff] at hw
      exact max_eq_left (by nlinarith [norm_nonneg w])
    have hd : HasFDerivAt (fun y : Eu n => (1 - ‖y‖ ^ 2) / 2)
        ((2 : ℝ)⁻¹ • (-((2 : ℕ) • (innerSL ℝ y : Eu n →L[ℝ] ℝ)))) y := by
      have := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1).mul_const (2 : ℝ)⁻¹
      simpa [div_eq_mul_inv] using this
    rw [((hd.congr_of_eventuallyEq e).hasLineDerivAt _).lineDeriv]
    simp [inner_ev]
  · rw [indicator_of_notMem (by simpa using h)]
    have e : (wt : Eu n → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
      have : IsOpen {w : Eu n | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [this.mem_nhds h] with w hw
      exact wt_eq_zero (le_of_lt hw)
    rw [(((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq e).hasLineDerivAt _).lineDeriv]
    simp

/-- The unnormalised mean value over the ball of radius `r`, scaled to the unit ball. -/
noncomputable def bm (f : Eu n → ℝ) (z : Eu n) (r : ℝ) : ℝ :=
  ∫ y in closedBall (0 : Eu n) 1, f (z + r • y)

lemma radial_ibp (hn : 1 ≤ n) {f : Eu n → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (z : Eu n) (r : ℝ) :
    ∫ y in closedBall (0 : Eu n) 1, fderiv ℝ f (z + r • y) y = r * ∫ y, wt y * Δ f (z + r • y) := by
  have hpd : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ f y (ev i)) := fun i =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpc : ∀ i, HasCompactSupport (fun y => fderiv ℝ f y (ev i)) := fun i =>
    hc.fderiv_apply ℝ (ev i)
  have hK := isCompact_closedBall (0 : Eu n) 1
  have hgc : ∀ i, Continuous fun y => fderiv ℝ f (z + r • y) (ev i) := fun i =>
    (hpd i).continuous.comp (by fun_prop)
  have hstep : ∀ i, ∫ y in closedBall (0 : Eu n) 1, y i * fderiv ℝ f (z + r • y) (ev i) =
      r * ∫ y, wt y * fderiv ℝ (fun y => fderiv ℝ f y (ev i)) (z + r • y) (ev i) := by
    intro i
    obtain ⟨C, hC⟩ := (hpd i).lipschitzWith_of_hasCompactSupport (hpc i) one_ne_zero
    have hg : LipschitzWith (C * ‖r‖₊) (fun y : Eu n => fderiv ℝ f (z + r • y) (ev i)) := by
      refine hC.comp (LipschitzWith.of_dist_le_mul fun a b => ?_)
      rw [dist_add_left, dist_smul₀]; rfl
    have h1 := hg.integral_lineDeriv_mul_eq (μ := volume) lipschitz_wt hasCompactSupport_wt (ev i)
    rw [← integral_const_mul]
    calc _ = ∫ y : Eu n, lineDeriv ℝ wt y (-ev i) * fderiv ℝ f (z + r • y) (ev i) := by
          rw [← integral_indicator measurableSet_closedBall]
          refine integral_congr_ae ?_
          filter_upwards [lineDeriv_wt hn i] with y hy
          rw [hy]
          by_cases hy' : y ∈ closedBall (0 : Eu n) 1
          · rw [indicator_of_mem hy', indicator_of_mem hy']
          · rw [indicator_of_notMem hy', indicator_of_notMem hy', zero_mul]
      _ = _ := by
          rw [← h1]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          have hd : HasFDerivAt (fun y : Eu n => fderiv ℝ f (z + r • y) (ev i))
              ((fderiv ℝ (fun y => fderiv ℝ f y (ev i)) (z + r • y)).comp
                (r • ContinuousLinearMap.id ℝ (Eu n))) y := by
            refine HasFDerivAt.comp y (((hpd i).differentiable one_ne_zero) _).hasFDerivAt ?_
            exact ((hasFDerivAt_id y).const_smul r).const_add z
          simp only [(hd.hasLineDerivAt _).lineDeriv, ContinuousLinearMap.comp_apply,
            _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
          ring
  have hI1 : ∀ i, IntegrableOn (fun y => y i * fderiv ℝ f (z + r • y) (ev i))
      (closedBall (0 : Eu n) 1) := fun i =>
    (((by fun_prop : Continuous fun y : Eu n => y i).mul (hgc i)).continuousOn).integrableOn_compact hK
  have hI2 : ∀ i, Integrable fun y => wt y *
      fderiv ℝ (fun y => fderiv ℝ f y (ev i)) (z + r • y) (ev i) := fun i => by
    refine Continuous.integrable_of_hasCompactSupport ?_ hasCompactSupport_wt.mul_right
    exact continuous_wt.mul ((((hpd i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp (by fun_prop))
  rw [integral_congr_ae (Eventually.of_forall fun y => clm_eq_sum (fderiv ℝ f (z + r • y)) y)]
  simp_rw [lap_eq_sum hf.contDiffAt, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hI1 i, integral_finsetSum _ fun i _ => hI2 i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hstep i

lemma hasDerivAt_bm (hn : 1 ≤ n) {f : Eu n → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (z : Eu n) (r : ℝ) : HasDerivAt (bm f z) (r * ∫ y, wt y * Δ f (z + r • y)) r := by
  rw [← radial_ibp hn hf hc]
  have hf1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv two_ne_zero
  obtain ⟨C, hC⟩ := hf1.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hK := isCompact_closedBall (0 : Eu n) 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (s := univ)
    (F := fun r y => f (z + r • y)) (F' := fun r y => fderiv ℝ f (z + r • y) y)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun r => (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact (hf.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact hK
  · exact Continuous.aestronglyMeasurable
      ((hf1.comp (by fun_prop : Continuous fun y : Eu n => z + r • y)).clm_apply continuous_id)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy s _
    refine ((fderiv ℝ f (z + s • y)).le_opNorm y).trans ?_
    rw [mem_closedBall_zero_iff] at hy
    nlinarith [hC (z + s • y), norm_nonneg (fderiv ℝ f (z + s • y)), norm_nonneg y]
  · exact integrableOn_const hK.measure_lt_top.ne
  · refine Eventually.of_forall fun y s _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => z + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add z
    exact ((hf.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt s h1

lemma bm_zero (f : Eu n → ℝ) (z : Eu n) :
    bm f z 0 = volume.real (closedBall (0 : Eu n) 1) * f z := by
  simp [bm, Measure.real]

lemma setAverage_closedBall_eq (f : Eu n → ℝ) (z : Eu n) {r : ℝ} (hr : 0 < r) :
    ⨍ y in closedBall z r, f y = (volume.real (closedBall (0 : Eu n) 1))⁻¹ * bm f z r := by
  have h1 := Measure.setIntegral_comp_smul volume (fun y => f (z + y)) (closedBall (0 : Eu n) 1)
    hr.ne'
  have h2 : r • closedBall (0 : Eu n) 1 = closedBall 0 r := by
    rw [smul_unitClosedBall, Real.norm_of_nonneg hr.le]
  have h3 : ∫ y in closedBall (0 : Eu n) r, f (z + y) = ∫ y in closedBall z r, f y := by
    have := (measurePreserving_add_left (volume : Measure (Eu n)) z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) f (closedBall z r)
    rw [← this]
    congr 2
    ext y; simp
  rw [h2, h3] at h1
  have h4 : volume.real (closedBall z r) =
      r ^ Module.finrank ℝ (Eu n) * volume.real (closedBall (0 : Eu n) 1) := by
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall' volume z hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, bm, h1, h4, abs_of_nonneg (by positivity), smul_eq_mul, smul_eq_mul]
  have : r ^ Module.finrank ℝ (Eu n) ≠ 0 := by positivity
  field_simp

lemma vol_unit_pos : 0 < volume.real (closedBall (0 : Eu n) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

section local_
variable {f : Eu n → ℝ} {Ω : Set (Eu n)} {z : Eu n} {r : ℝ}

/-- The comparison of the mean value with the value at the centre, for a sign `σ` of the
Laplacian. -/
lemma average_le_aux (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hr : 0 < r)
    (h : closedBall z r ⊆ Ω) (hΔ : ∀ y ∈ closedBall z r, Δ f y ≤ 0) :
    ⨍ y in closedBall z r, f y ≤ f z := by
  obtain ⟨F, hF, hFc, -, hFe⟩ := exists_cutoff (k := 2) hΩ hf hr.le h
  have hmono : AntitoneOn (bm F z) (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun s _ => (hasDerivAt_bm hn hF hFc z s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_bm hn hF hFc z s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_bm hn hF hFc z s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos hs.1.le (integral_nonpos fun y => ?_)
    rcases le_or_gt 1 ‖y‖ with hy | hy
    · simp [wt_eq_zero hy]
    · have hm : z + s • y ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
        nlinarith [hs.1, hs.2, norm_nonneg y]
      rw [(laplacian_congr_nhds (hFe _ hm)).eq_of_nhds]
      exact mul_nonpos_of_nonneg_of_nonpos (wt_nonneg y) (hΔ _ hm)
  have h1 := hmono (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le) hr.le
  have h2 : ⨍ y in closedBall z r, f y = ⨍ y in closedBall z r, F y := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun measurableSet_closedBall fun y hy => ((hFe y hy).eq_of_nhds).symm
  rw [h2, setAverage_closedBall_eq _ _ hr, ← (hFe z (mem_closedBall_self hr.le)).eq_of_nhds]
  rw [bm_zero] at h1
  rw [inv_mul_le_iff₀ vol_unit_pos]
  exact h1

/-- A function that satisfies the mean value inequality on all small balls around `z` has a
Laplacian `≤ 0` at `z`. -/
lemma laplacian_nonpos (hn : 1 ≤ n) (hf : ContDiff ℝ 2 f)
    (hm : ∀ r, 0 < r → ⨍ y in closedBall z r, f y ≤ f z) : Δ f z ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hcont : ContinuousAt (Δ f) z := (continuous_lap hf).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_const_lt hpos)
  set r := δ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hsub : closedBall z r ⊆ ball z δ := closedBall_subset_ball (by linarith)
  obtain ⟨F, hF, hFc, -, hFe⟩ := exists_cutoff (k := 2) (isOpen_ball (x := z) (ε := δ))
    (fun y _ => hf.contDiffAt) hr.le hsub
  have hmono : StrictMonoOn (bm F z) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (fun s _ => (hasDerivAt_bm hn hF hFc z s).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_bm hn hF hFc z s).deriv]
    refine mul_pos hs.1 ?_
    have hm : ∀ y : Eu n, ‖y‖ < 1 → 0 < Δ F (z + s • y) := fun y hy => by
      have hm : z + s • y ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
        nlinarith [hs.1, hs.2, norm_nonneg y]
      rw [(laplacian_congr_nhds (hFe _ hm)).eq_of_nhds]
      exact hball _ (hsub hm)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (continuous_wt.mul ((continuous_lap hF).comp (by fun_prop))) hasCompactSupport_wt.mul_right
      (fun y => ?_) (mul_pos (wt_pos (by simp)) (hm 0 (by simp))).ne'
    rcases le_or_gt 1 ‖y‖ with hy | hy
    · simp [wt_eq_zero hy]
    · exact mul_nonneg (wt_nonneg y) (hm y hy).le
  have h1 := hmono (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le) hr
  have h3 := hm r hr
  have h2 : ⨍ y in closedBall z r, f y = ⨍ y in closedBall z r, F y := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun measurableSet_closedBall fun y hy => ((hFe y hy).eq_of_nhds).symm
  rw [h2, setAverage_closedBall_eq _ _ hr, ← (hFe z (mem_closedBall_self hr.le)).eq_of_nhds,
    inv_mul_le_iff₀ vol_unit_pos, ← bm_zero] at h3
  exact absurd h1 (not_lt.2 h3)

end local_

/-- Integration by parts for a twice differentiable function of compact support. -/
lemma integral_mul_lap {f ψ : Eu n → ℝ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∫ y, f y * Δ ψ y = -∑ i, ∫ y, fderiv ℝ f y (ev i) * fderiv ℝ ψ y (ev i) := by
  have hpd : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ ψ y (ev i)) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpc : ∀ i, HasCompactSupport (fun y => fderiv ℝ ψ y (ev i)) := fun i =>
    hc.fderiv_apply ℝ (ev i)
  have hcf : ∀ i, Continuous fun y => fderiv ℝ f y (ev i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcp : ∀ i, Continuous fun y => fderiv ℝ (fun y => fderiv ℝ ψ y (ev i)) y (ev i) := fun i =>
    ((hpd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : ∀ i, Integrable fun y => f y * fderiv ℝ (fun y => fderiv ℝ ψ y (ev i)) y (ev i) :=
    fun i => (hf.continuous.mul (hcp i)).integrable_of_hasCompactSupport
      ((hpc i).fderiv_apply ℝ (ev i)).mul_left
  simp_rw [lap_eq_sum hψ.contDiffAt, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hI i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hcf i).mul (hpd i).continuous).integrable_of_hasCompactSupport (hpc i).mul_left) (hI i)
    ((hf.continuous.mul (hpd i).continuous).integrable_of_hasCompactSupport (hpc i).mul_left)
    (fun y _ => hf.differentiable one_ne_zero y)
    (fun y _ => (hpd i).differentiable one_ne_zero y)

/-- Green's second identity for a function of compact support. -/
lemma integral_mul_lap_comm {f ψ : Eu n → ℝ} (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) : ∫ y, f y * Δ ψ y = ∫ y, ψ y * Δ f y := by
  rw [integral_mul_lap (hf.of_le (by norm_num)) hψ hc]
  have hpd : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ f y (ev i)) := fun i =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcp : ∀ i, Continuous fun y => fderiv ℝ (fun y => fderiv ℝ f y (ev i)) y (ev i) := fun i =>
    ((hpd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcψ : ∀ i, Continuous fun y => fderiv ℝ ψ y (ev i) := fun i =>
    (hψ.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hI : ∀ i, Integrable fun y => ψ y * fderiv ℝ (fun y => fderiv ℝ f y (ev i)) y (ev i) :=
    fun i => (hψ.continuous.mul (hcp i)).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [lap_eq_sum hf.contDiffAt, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hI i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hcψ i).mul (hpd i).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (ev i)).mul_right) (hI i)
    ((hψ.continuous.mul (hpd i).continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun y _ => hψ.differentiable two_ne_zero y)
    (fun y _ => (hpd i).differentiable one_ne_zero y)]
  simp_rw [mul_comm (fderiv ℝ f _ (ev i))]

end FinelyOpenFinitePaths
