import Conjectures.NormalityBeyondPisot.Scenery

/-!
# Decay at the centre and continuity of the scaling flow

For a nontrivial distribution on which one magnification acts ergodically, the mass of the balls
about `0` decays exponentially. The magnification is continuous at almost every scenery.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

variable {Q : Measure Scene} [IsProbabilityMeasure Q]

lemma zoom_zero (θ : Scene) : zoom 0 θ = θ := by
  have hb : ball 0 0 = Icc (-1 : ℝ) 1 := by simp [ball]
  have h1 : onLine θ (ball 0 0) = 1 := by
    rw [hb]; exact prob_compl_eq_zero_iff measurableSet_Icc |>.1 (onLine_ae θ)
  refine onLine_injective ?_
  rw [zoom, onLine_scene (by rw [h1]; exact one_ne_zero) (measure_ne_top _ _), h1, inv_one, one_smul,
    Measure.restrict_eq_self_of_ae_mem (by rw [hb]; exact onLine_ae θ)]
  simp

/-- The iterates of a magnification. -/
lemma iterate_zoom {w : ℝ} (hw : 0 ≤ w) {θ : Scene} (h : ∀ n : ℕ, onLine θ (ball 0 (n * w)) ≠ 0)
    (n : ℕ) : (zoom w)^[n] θ = zoom (n * w) θ := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zoom_zero]; rfl
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * w = n * w + w := by push_cast; ring
    have h1 := h (n + 1)
    have h2 := zoom_scene (μ := onLine θ) (x := 0) (u := n * w) hw (by rw [← e]; exact h1) (measure_ne_top _ _)
    rw [← e] at h2
    rw [Function.iterate_succ_apply', ih]
    exact h2

/-- The mass of a small ball as a product. -/
lemma mass_iterate {w : ℝ} (hw : 0 ≤ w) {θ : Scene} (h : ∀ n : ℕ, onLine θ (ball 0 (n * w)) ≠ 0) (n : ℕ) :
    (onLine θ).real (ball 0 (n * w)) * (onLine ((zoom w)^[n] θ)).real (ball 0 w)
      = (onLine θ).real (ball 0 ((n + 1 : ℕ) * w)) := by
  have e : ((n + 1 : ℕ) : ℝ) * w = n * w + w := by push_cast; ring
  have h1 := scene_ball (μ := onLine θ) (x := 0) hw (h n) (measure_ne_top _ _)
  rw [iterate_zoom hw h, zoom, measureReal_def, measureReal_def, measureReal_def, h1, ← ENNReal.toReal_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (h n) (measure_ne_top _ _), one_mul, e]

/-- **Exponential decay of the mass at the centre.** -/
theorem exists_centre_decay {w : ℝ} (hw : 0 < w) (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q)
    (h : Ergodic (zoom w) Q) (hQ : Q ≠ Measure.dirac pointScene) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ θ ∂Q, ∀ᶠ n : ℕ in atTop, (onLine θ).real (ball 0 (n * w)) ≤ exp (-(η * n)) := by
  set F : Scene → ℝ := fun θ => min 1 (-log ((onLine θ).real (ball 0 w))) with hF
  have hFm : Measurable F := measurable_const.min
    (Kernel.measurable_coe onLine (measurableSet_ball 0 w)).ennreal_toReal.log.neg
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ => le_min zero_le_one
    (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one))
  have hFi : Integrable F Q := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by rw [Real.norm_of_nonneg (hF0 θ)]; exact min_le_left _ _)
  have hpos : ∀ᵐ θ ∂Q, ∀ n : ℕ, onLine θ (ball 0 (n * w)) ≠ 0 :=
    ae_all_iff.2 fun n => ae_ball_ne_zero (hinv _ (by positivity))
  have hc : 0 < ∫ θ, F θ ∂Q := by
    refine lt_of_le_of_ne (integral_nonneg hF0) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg hF0 hFi).1 h0.symm
    have h2 : ∀ᵐ θ ∂Q, ∀ n : ℕ, F ((zoom w)^[n] θ) = 0 :=
      ae_all_iff.2 fun n => (h.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae h1
    obtain ⟨θ, h3, h4, h5⟩ := (h2.and (hpos.and (ae_ne_pointScene h hQ))).exists
    have h6 : ∀ n : ℕ, (onLine θ).real (ball 0 (n * w)) = 1 := by
      intro n
      induction n with
      | zero =>
        have hb : ball 0 (((0 : ℕ) : ℝ) * w) = Icc (-1 : ℝ) 1 := by simp [ball]
        rw [hb, measureReal_def, prob_compl_eq_zero_iff measurableSet_Icc |>.1 (onLine_ae θ)]; rfl
      | succ n ih =>
        rw [← mass_iterate hw.le h4, ih, one_mul]
        have h7 : 0 < (onLine ((zoom w)^[n] θ)).real (ball 0 w) := by
          have h8 : 0 < (onLine θ).real (ball 0 ((n + 1 : ℕ) * w)) :=
            ENNReal.toReal_pos (h4 (n + 1)) (measure_ne_top _ _)
          rw [← mass_iterate hw.le h4, ih, one_mul] at h8; exact h8
        have h9 : -log ((onLine ((zoom w)^[n] θ)).real (ball 0 w)) = 0 := by
          have h10 := h3 n
          simp only [hF] at h10
          rcases min_choice (1 : ℝ) (-log ((onLine ((zoom w)^[n] θ)).real (ball 0 w))) with h11 | h11 <;>
            rw [h11] at h10
          · exact absurd h10 one_ne_zero
          · exact h10
        exact eq_one_of_pos_of_log_eq_zero h7 (neg_eq_zero.1 h9)
    refine h5 (onLine_injective ?_)
    rw [onLine_pointScene]
    have h7 : ∀ᵐ v ∂(onLine θ), v = 0 := by
      have h8 : ∀ᵐ v ∂(onLine θ), ∀ n : ℕ, v ∈ ball 0 (n * w) := ae_all_iff.2 fun n => by
        have h9 : onLine θ (ball 0 (n * w)) = 1 := by
          rw [← ofReal_measureReal, h6, ENNReal.ofReal_one]
        exact prob_compl_eq_zero_iff (measurableSet_ball _ _) |>.2 h9
      filter_upwards [h8] with v hv
      have h9 : Tendsto (fun n : ℕ => exp (-(n * w))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hw)
      refine abs_nonpos_iff.1 (ge_of_tendsto h9 (Eventually.of_forall fun n => ?_))
      have := hv n
      rw [ball, zero_sub, zero_add] at this
      exact abs_le.2 this
    refine Measure.ext fun A hA => ?_
    rw [Measure.dirac_apply' _ hA]
    by_cases hp : (0 : ℝ) ∈ A
    · have h8 : A =ᵐ[onLine θ] univ := eventuallyEqSet_univ.2 (h7.mono fun v hv => hv ▸ hp)
      rw [measure_congr h8, measure_univ, indicator_of_mem hp, Pi.one_apply]
    · rw [indicator_of_notMem hp]
      exact measure_eq_zero_iff_ae_notMem.2 (h7.mono fun v hv => hv ▸ hp)
  refine ⟨(∫ θ, F θ ∂Q) / 2, by positivity, ?_⟩
  filter_upwards [hpos, AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic h hFi] with θ h1 h2
  have hmass : ∀ n : ℕ, 0 < (onLine θ).real (ball 0 (n * w)) := fun n =>
    ENNReal.toReal_pos (h1 n) (measure_ne_top _ _)
  have h3 : ∀ n : ℕ, ∑ j ∈ Finset.range n, F ((zoom w)^[j] θ) ≤ -log ((onLine θ).real (ball 0 (n * w))) := by
    intro n
    induction n with
    | zero => simpa using neg_nonneg.2 (log_nonpos measureReal_nonneg (measureReal_le_one (μ := onLine θ)))
    | succ n ih =>
      have h4 := mass_iterate hw.le h1 n
      have h5 : (onLine ((zoom w)^[n] θ)).real (ball 0 w) ≠ 0 := fun h5 => by
        rw [h5, mul_zero] at h4; exact (hmass (n + 1)).ne h4
      rw [Finset.sum_range_succ, ← h4, log_mul (hmass n).ne' h5, neg_add]
      exact add_le_add ih (min_le_right _ _)
  filter_upwards [h2.eventually (lt_mem_nhds (half_lt_self hc)), eventually_gt_atTop 0] with n h4 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, lt_inv_mul_iff₀ hn'] at h4
  rw [← log_le_iff_le_exp (hmass n)]
  linarith [h3 n]

/-- Continuity of a magnification. -/
lemma continuousAt_zoom {u : ℝ} {θ : Scene} (h0 : onLine θ (ball 0 u) ≠ 0)
    (h1 : onLine θ {1 * exp (-u)} = 0) (h2 : onLine θ {-1 * exp (-u)} = 0) : ContinuousAt (zoom u) θ := by
  have h := continuousAt_cutLaw (A := Scene) origin (θ := id) (a₀ := θ) continuousAt_id (J := univ ×ˢ ball 0 u)
    (MeasurableSet.univ.prod (measurableSet_ball 0 u)) (ψ := fun r => exp u * (r.2 - 0)) (by fun_prop)
    (fun r hr => abs_le.1 (mem_ball.1 hr.2)) (by simpa using h0) ?_
  · have e : (fun θ : Scene => cutLaw origin (id θ) {v | (θ, v) ∈ (univ ×ˢ ball 0 u : Set (Scene × ℝ))}
        fun v => exp u * (v - 0)) = zoom u := by
      ext1 θ
      simp only [mem_prod, mem_univ, true_and, ofPred_mem_eq]; rfl
    rwa [e] at h
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2] with v hv1 hv2
    refine ⟨?_, by fun_prop⟩
    rw [frontier_univ_prod_eq, ball, frontier_Icc (by linarith [exp_pos (-u)])]
    rintro ⟨-, h3 | h3⟩
    · exact hv2 (by have h4 : v = 0 - exp (-u) := h3
                    rw [mem_singleton_iff, h4]; ring)
    · exact hv1 (by have h4 : v = 0 + exp (-u) := h3
                    rw [mem_singleton_iff, h4]; ring)

/-- The scaling flow is continuous at almost every scenery of an invariant distribution. -/
lemma ae_continuousAt_zoom (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᵐ θ ∂Q, ContinuousAt (zoom u) θ := by
  filter_upwards [ae_ball_ne_zero (hinv u hu), ae_no_atom hinv (ε := 1) (by simp) one_ne_zero u hu,
    ae_no_atom hinv (ε := -1) (by simp) (by norm_num) u hu] with θ h0 h1 h2
  exact continuousAt_zoom h0 h1 h2

end NormalityBeyondPisot
