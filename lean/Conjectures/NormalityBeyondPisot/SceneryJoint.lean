import Conjectures.NormalityBeyondPisot.SceneryAverage

/-!
# The joint limit of phase, scenery, remainder and image length

Convergence in total variation of the greedy pair lets it be replaced by its limit law. Normalized
restriction of the scenery is continuous at almost every point of the product limit.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- Integrals of bounded functions against probabilities that are close on every event. -/
lemma integral_sub_le_of_tv {F : Type*} [MeasurableSpace F] {ν ν' : Measure F} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {ε : ℝ} (hε : ∀ A, MeasurableSet A → |ν.real A - ν'.real A| ≤ ε) {f : F → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C) : |∫ q, f q ∂ν - ∫ q, f q ∂ν'| ≤ 2 * C * ε := by
  obtain ⟨q₀⟩ := ν.nonempty_of_neZero
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC q₀)
  have hi : ∀ (ρ : Measure F) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have h1 : ∀ (ρ : Measure F) [IsProbabilityMeasure ρ], ∫ q, f q ∂ρ + C
      = ∫ t in Ioc 0 (2 * C), ρ.real {q | t ≤ f q + C} := fun ρ _ => by
    have h2 := Integrable.integral_eq_integral_Ioc_meas_le (μ := ρ) (f := fun q => f q + C) (M := 2 * C)
      ((hi ρ).add (integrable_const C)) ?_ ?_
    · rw [← h2, integral_add (hi ρ) (integrable_const C)]; simp
    · exact Eventually.of_forall fun q => by
        change 0 ≤ f q + C; linarith [(abs_le.1 (hC q)).1]
    · exact Eventually.of_forall fun q => by
        change f q + C ≤ 2 * C; linarith [(abs_le.1 (hC q)).2]
  have hmono : ∀ (ρ : Measure F) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t => ρ.real {q | t ≤ f q + C}) (Ioc 0 (2 * C)) := fun ρ _ => by
    have ha : Antitone fun t => ρ.real {q | t ≤ f q + C} := fun s t hst =>
      measureReal_mono fun q hq => le_trans hst hq
    exact (ha.antitoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have e : ∫ q, f q ∂ν - ∫ q, f q ∂ν' = ∫ t in Ioc 0 (2 * C),
      (ν.real {q | t ≤ f q + C} - ν'.real {q | t ≤ f q + C}) := by
    rw [integral_sub (hmono ν) (hmono ν'), ← h1, ← h1]; ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun t _ => ?_).trans_eq ?_
  · exact hε _ (measurableSet_le measurable_const (hf.add_const _))
  · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring

variable {α β b : ℝ} {μ : Measure ℝ} {h : α ≤ β}

lemma map_pair_gridKer (x : ℝ) : (gridKer h x).map (fun ω => (gt ω, gy ω))
    = (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h2 := isProbabilityMeasure_comap_coe (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc (by simp)
  have h3 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  rw [gridKer_apply, Measure.map_map (measurable_gt.prodMk measurable_gy) (by fun_prop),
    ← map_comap_subtype_coe measurableSet_Icc, ← map_comap_subtype_coe measurableSet_Ico,
    Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
  rfl

section joint

variable {Q : Measure Scene} [IsProbabilityMeasure Q] {x : ℝ}

/-- Phase, scenery, remainder and image length. -/
noncomputable def fullObs (b : ℝ) (μ : Measure ℝ) (x : ℝ) (k : ℕ) (ω : Grid α β) : (ℝ × Scene) × (ℝ × ℝ) :=
  (phaseScene b μ x k ω, (greedy b)^[k] (gy ω), imageLength b k (gy ω))

lemma measurable_fullObs [SFinite μ] (k : ℕ) : Measurable (fullObs b μ x k : Grid α β → _) :=
  (measurable_phaseScene k).prodMk ((((measurable_greedy b).iterate k).comp measurable_gy).prodMk
    ((measurable_imageLength b k).comp measurable_gy))

/-- **The joint limit is a product.** -/
theorem fullObs_limit [IsLocallyFiniteMeasure μ] (hb : 1 < b)
    (hlim : IsTimeLimit (gridKer h) x (phaseScene b μ x) atTop ((volume.restrict (Icc (0 : ℝ) 1)).prod Q)) :
    IsTimeLimit (gridKer h) x (fullObs b μ x) atTop
      (((volume.restrict (Icc (0 : ℝ) 1)).prod Q).prod (jointLimit b)) := by
  intro g
  have hJ := isProbabilityMeasure_jointLimit hb
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hU' : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨ε, hε, hTV⟩ := joint_law_tendsto hb
  have hpm : ∀ k, Measurable fun y => ((greedy b)^[k] y, imageLength b k y) := fun k =>
    ((measurable_greedy b).iterate k).prodMk (measurable_imageLength b k)
  have hprob : ∀ k, IsProbabilityMeasure ((volume.restrict (Ico (0 : ℝ) 1)).map
      fun y => ((greedy b)^[k] y, imageLength b k y)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff (hpm k).aemeasurable).2 hU'
  -- integrate out the greedy pair
  let G : (ℝ × Scene) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q => ∫ r, g (q, r) ∂(jointLimit b))
    (continuous_of_dominated (bound := fun _ => ‖g‖) (fun q => (g.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (fun q => Eventually.of_forall fun r => g.norm_coe_le_norm _) (integrable_const _)
      (Eventually.of_forall fun r => g.continuous.comp (by fun_prop))) ‖g‖
    (fun q => by
      have := norm_integral_le_of_norm_le_const (μ := jointLimit b) (f := fun r => g (q, r)) (C := ‖g‖)
        (Eventually.of_forall fun r => g.norm_coe_le_norm _)
      simpa using this)
  have hG : ∀ q, G q = ∫ r, g (q, r) ∂(jointLimit b) := fun q => rfl
  have h1 := hlim G
  have e1 : ∫ q, G q ∂((volume.restrict (Icc (0 : ℝ) 1)).prod Q)
      = ∫ q, g q ∂(((volume.restrict (Icc (0 : ℝ) 1)).prod Q).prod (jointLimit b)) := by
    rw [integral_prod _ (g.integrable _)]; rfl
  rw [e1] at h1
  -- the error at each time
  have hdiff : ∀ k, |∫ ω, g (fullObs b μ x k ω) ∂(gridKer h x) - ∫ ω, G (phaseScene b μ x k ω) ∂(gridKer h x)|
      ≤ 2 * ‖g‖ * ε k := by
    intro k
    set s : ℝ → Scene := fun t => scene μ x (cellTime b k t) with hs
    have hsm : Measurable s := (measurable_scene μ).comp (measurable_const.prodMk
      ((measurable_const.sub measurable_id).mul_const _))
    have hFm : Measurable fun q : ℝ × ℝ => g ((q.1, s q.1), (greedy b)^[k] q.2, imageLength b k q.2) :=
      g.continuous.measurable.comp ((measurable_fst.prodMk (hsm.comp measurable_fst)).prodMk
        ((hpm k).comp measurable_snd))
    have hGm : Measurable fun t : ℝ => G (t, s t) := G.continuous.measurable.comp (measurable_id.prodMk hsm)
    have e2 : ∫ ω, g (fullObs b μ x k ω) ∂(gridKer h x)
        = ∫ t in Icc (0 : ℝ) 1, ∫ r, g ((t, s t), r) ∂((volume.restrict (Ico (0 : ℝ) 1)).map
          fun y => ((greedy b)^[k] y, imageLength b k y)) := by
      have h2 := integral_map (μ := gridKer h x) (measurable_gt.prodMk measurable_gy).aemeasurable
        hFm.aestronglyMeasurable
      rw [map_pair_gridKer, integral_prod _ (Integrable.of_bound hFm.aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun q => g.norm_coe_le_norm _))] at h2
      refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
      have hc : Continuous fun r : ℝ × ℝ => g ((t, s t), r) := g.continuous.comp (by fun_prop)
      exact (integral_map (hpm k).aemeasurable hc.aestronglyMeasurable).symm
    have e3 : ∫ ω, G (phaseScene b μ x k ω) ∂(gridKer h x) = ∫ t in Icc (0 : ℝ) 1, G (t, s t) := by
      rw [← map_gt_gridKer (h := h) x, integral_map measurable_gt.aemeasurable hGm.aestronglyMeasurable]; rfl
    have hb1 : ∀ t, |(∫ r, g ((t, s t), r) ∂((volume.restrict (Ico (0 : ℝ) 1)).map
        fun y => ((greedy b)^[k] y, imageLength b k y))) - G (t, s t)| ≤ 2 * ‖g‖ * ε k := fun t =>
      integral_sub_le_of_tv (hTV k) (f := fun r => g ((t, s t), r))
        (g.continuous.comp (by fun_prop)).measurable fun r => g.norm_coe_le_norm _
    have hi1 : Integrable (fun t => ∫ r, g ((t, s t), r) ∂((volume.restrict (Ico (0 : ℝ) 1)).map
        fun y => ((greedy b)^[k] y, imageLength b k y))) (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hm : Measurable fun q : ℝ × (ℝ × ℝ) => g ((q.1, s q.1), q.2) :=
        g.continuous.measurable.comp ((measurable_fst.prodMk (hsm.comp measurable_fst)).prodMk measurable_snd)
      refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun t => ?_)
      have := norm_integral_le_of_norm_le_const (μ := (volume.restrict (Ico (0 : ℝ) 1)).map
        fun y => ((greedy b)^[k] y, imageLength b k y)) (f := fun r => g ((t, s t), r)) (C := ‖g‖)
        (Eventually.of_forall fun r => g.norm_coe_le_norm _)
      simpa using this
    have hi2 : Integrable (fun t => G (t, s t)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      Integrable.of_bound hGm.aestronglyMeasurable ‖G‖ (Eventually.of_forall fun t => G.norm_coe_le_norm _)
    rw [e2, e3, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hb1)).trans_eq ?_
    simp
  have h3 : Tendsto (fun k => ∫ ω, g (fullObs b μ x (k + 1) ω) ∂(gridKer h x)
      - ∫ ω, G (phaseScene b μ x (k + 1) ω) ∂(gridKer h x)) atTop (𝓝 0) := by
    have h4 := (hε.const_mul (2 * ‖g‖)).comp (tendsto_add_atTop_nat 1)
    rw [mul_zero] at h4
    exact squeeze_zero_norm (fun k => hdiff (k + 1)) h4
  have h5 := h1.add h3.cesaro
  rw [add_zero] at h5
  refine h5.congr fun N => ?_
  rw [avg, avg, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => add_sub_cancel _ _

end joint

end NormalityBeyondPisot
