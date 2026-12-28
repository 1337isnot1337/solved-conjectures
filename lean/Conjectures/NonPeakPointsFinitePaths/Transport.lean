import Conjectures.NonPeakPointsFinitePaths.Distance
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Transport along a vector field (Proposition 3)

A *timed path* is a pair `(L, γ)` of a real number and a continuous map `γ : [0,1] → ℂ`.  It is
*good* for `x₀` if `L ≥ 0`, `γ` is Lipschitz with the constant `L`, and `γ(0) = x₀`.

The main result `exists_plan` is Proposition 3 of the paper: for an integrable field `X` that
vanishes outside `K` and has divergence `δ - μ` there is a probability measure on the good timed
paths such that the end of the path has the law `μ` and
`E[L · |{t : γ(t) ∈ A}|] ≤ ∫_A |X| dA` for all Borel sets `A`.

The proof differs from the paper.  For one weight `w` the inequality
`E[L ∫ w(γ)] ≤ ∫ w |X| + ε` follows from `integral_weightDist_le` with nearly shortest paths.
Finitely many weights are handled by separation of convex sets in `ℝⁿ`, and all weights by the
theorem of Prokhorov.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric unitInterval
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff

namespace NonPeakPointsFinitePaths

/-- A real number together with a continuous path in the plane. -/
abbrev TimedPath := ℝ × C(I, ℂ)

/-- The path starts at `x₀` and is Lipschitz with the constant `p.1`. -/
def goodPaths (x₀ : ℂ) : Set TimedPath :=
  {p | 0 ≤ p.1 ∧ LipschitzWith p.1.toNNReal p.2 ∧ p.2 0 = x₀}

lemma isClosed_goodPaths (x₀ : ℂ) : IsClosed (goodPaths x₀) := by
  have hev : ∀ t : I, Continuous fun p : TimedPath => p.2 t := fun t =>
    (ContinuousEvalConst.continuous_eval_const t).comp continuous_snd
  have : goodPaths x₀ = {p | 0 ≤ p.1} ∩ ((⋂ s : I, ⋂ t : I,
      {p | dist (p.2 s) (p.2 t) ≤ (p.1.toNNReal : ℝ) * dist s t}) ∩ {p | p.2 0 = x₀}) := by
    ext p
    simp only [goodPaths, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    exact ⟨fun h s t => h.dist_le_mul s t, fun h => LipschitzWith.of_dist_le_mul h⟩
  rw [this]
  refine (isClosed_le continuous_const continuous_fst).inter
    (IsClosed.inter (isClosed_iInter fun s => isClosed_iInter fun t => ?_)
      (isClosed_eq (hev 0) continuous_const))
  refine isClosed_le ((hev s).dist (hev t)) ?_
  exact (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst)).mul_const _

/-- The weighted cost `L ∫₀¹ w(γ(t)) dt` of a timed path. -/
noncomputable def pathCost (w : ℂ →ᵇ ℝ≥0) (p : TimedPath) : ℝ := p.1 * ∫ t : I, (w (p.2 t) : ℝ)

section pathCost

variable (w : ℂ →ᵇ ℝ≥0)

lemma continuous_weight : Continuous fun z => (w z : ℝ) :=
  NNReal.continuous_coe.comp w.continuous

lemma integrable_weight_path (γ : C(I, ℂ)) : Integrable (fun t : I => (w (γ t) : ℝ)) :=
  ((continuous_weight w).comp γ.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma continuous_pathCost : Continuous (pathCost w) := by
  refine continuous_fst.mul ?_
  have : Continuous fun γ : C(I, ℂ) => ∫ t : I, (w (γ t) : ℝ) := by
    refine continuous_of_dominated (bound := fun _ => (weightBound w : ℝ))
      (fun γ => (integrable_weight_path w γ).aestronglyMeasurable)
      (fun γ => Eventually.of_forall fun t => ?_) (integrable_const _)
      (Eventually.of_forall fun t => (continuous_weight w).comp
        (ContinuousEvalConst.continuous_eval_const t))
    simpa using weight_le w (γ t)
  exact this.comp continuous_snd

lemma pathCost_nonneg {p : TimedPath} (hp : 0 ≤ p.1) : 0 ≤ pathCost w p :=
  mul_nonneg hp (integral_nonneg fun _ => NNReal.coe_nonneg _)

lemma pathCost_le {p : TimedPath} (hp : 0 ≤ p.1) : pathCost w p ≤ p.1 * weightBound w := by
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc _ ≤ ∫ _ : I, (weightBound w : ℝ) :=
        integral_mono (integrable_weight_path w _) (integrable_const _) fun t => weight_le w _
    _ = _ := by simp

lemma pathCost_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (v : ι → ℂ →ᵇ ℝ≥0) (p : TimedPath) :
    pathCost (∑ i ∈ s, c i • v i) p = ∑ i ∈ s, (c i : ℝ) * pathCost (v i) p := by
  have h : ∀ z, (((∑ i ∈ s, c i • v i : ℂ →ᵇ ℝ≥0) z : ℝ≥0) : ℝ) =
      ∑ i ∈ s, (c i : ℝ) * (v i z : ℝ) := fun z => by
    rw [BoundedContinuousFunction.sum_apply]; push_cast; rfl
  simp only [pathCost, h]
  rw [integral_finsetSum _ fun i _ => (integrable_weight_path (v i) p.2).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]; ring

end pathCost

/-- The curve `η` on `[0, L]`, parametrised by the unit interval. -/
noncomputable def rescale (L : ℝ) (η : ℝ → ℂ) (hη : Continuous η) : TimedPath :=
  (L, ⟨fun t => η (L * t), by fun_prop⟩)

lemma rescale_mem {x₀ y : ℂ} {L : ℝ} {η : ℝ → ℂ} (h : IsCurve x₀ L η y) :
    rescale L η h.lip.continuous ∈ goodPaths x₀ ∧ (rescale L η h.lip.continuous).2 1 = y := by
  refine ⟨⟨h.nonneg, LipschitzWith.of_dist_le_mul fun s t => ?_, ?_⟩, ?_⟩
  · refine (h.lip.dist_le_mul _ _).trans (le_of_eq ?_)
    change ((1 : ℝ≥0) : ℝ) * dist (L * (s : ℝ)) (L * t) = (L.toNNReal : ℝ) * dist s t
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ h.nonneg, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg h.nonneg]; rfl
  · simpa [rescale] using h.start
  · simpa [rescale] using h.stop

lemma pathCost_rescale (w : ℂ →ᵇ ℝ≥0) (L : ℝ) (η : ℝ → ℂ) (hη : Continuous η) :
    pathCost w (rescale L η hη) = cost w L η := by
  have h1 : ∫ t : I, (w (η (L * (t : ℝ))) : ℝ) = ∫ t in (0 : ℝ)..1, (w (η (L * t)) : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      (fun t : ℝ => (w (η (L * t)) : ℝ))
  change L * ∫ t : I, (w (η (L * (t : ℝ))) : ℝ) = _
  rw [h1, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left (fun s => (w (η s) : ℝ)),
    mul_zero, mul_one, cost]

/-- The laws on timed paths that are used in the approximation. -/
structure IsPlan (x₀ : ℂ) (μ : Measure ℂ) (P : Measure TimedPath) : Prop where
  prob : IsProbabilityMeasure P
  good : ∀ᵐ p ∂P, p ∈ goodPaths x₀
  law : P.map (fun p => p.2 1) = μ
  bdd : ∃ B : ℝ, ∀ᵐ p ∂P, p.1 ≤ B

lemma continuous_endpoint : Continuous fun p : TimedPath => p.2 1 :=
  (ContinuousEvalConst.continuous_eval_const (1 : I)).comp continuous_snd

lemma IsPlan.integrable {x₀ : ℂ} {μ : Measure ℂ} {P : Measure TimedPath} (h : IsPlan x₀ μ P)
    (w : ℂ →ᵇ ℝ≥0) : Integrable (pathCost w) P := by
  have := h.prob
  obtain ⟨B, hB⟩ := h.bdd
  refine Integrable.of_bound (continuous_pathCost w).aestronglyMeasurable (B * weightBound w) ?_
  filter_upwards [hB, h.good] with p hp hg
  rw [Real.norm_of_nonneg (pathCost_nonneg w hg.1)]
  exact (pathCost_le w hg.1).trans (mul_le_mul_of_nonneg_right hp (NNReal.coe_nonneg _))

/-- Convex combinations of plans are plans. -/
lemma IsPlan.convexComb {x₀ : ℂ} {μ : Measure ℂ} {P Q : Measure TimedPath} (hP : IsPlan x₀ μ P)
    (hQ : IsPlan x₀ μ Q) {a b : ℝ≥0} (hab : a + b = 1) : IsPlan x₀ μ (a • P + b • Q) := by
  have := hP.prob
  have := hQ.prob
  have hab' : (a : ℝ≥0∞) + b = 1 := by exact_mod_cast hab
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab']
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hP.good _, Measure.ae_smul_measure hQ.good _⟩
  · rw [Measure.map_add _ _ continuous_endpoint.measurable, Measure.map_smul _ continuous_endpoint.aemeasurable,
      Measure.map_smul _ continuous_endpoint.aemeasurable,
      hP.law, hQ.law, ← add_smul, hab, one_smul]
  · obtain ⟨B, hB⟩ := hP.bdd
    obtain ⟨C, hC⟩ := hQ.bdd
    refine ⟨max B C, ?_⟩
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (hB.mono fun p hp => hp.trans (le_max_left _ _)) _,
      Measure.ae_smul_measure (hC.mono fun p hp => hp.trans (le_max_right _ _)) _⟩

section oneWeight

variable {K : Set ℂ} {x₀ : ℂ} {μ : Measure ℂ}

/-- Nearly shortest paths, chosen measurably. -/
lemma exists_plan_near_weightDist (hK : IsCompact K) [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    (w : ℂ →ᵇ ℝ≥0) {c : ℝ} (hc : 0 < c) (hw : ∀ z, c ≤ w z) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsPlan x₀ μ P ∧
      ∫ p, pathCost w p ∂P ≤ ∫ y, weightDist w x₀ y ∂μ + ε * (1 + 2 * weightBound w) := by
  classical
  choose L η hη hcost using fun j : ℕ => exists_cost_lt w x₀ (denseSeq ℂ j) hε
  have hj : ∀ y : ℂ, ∃ j, dist y (denseSeq ℂ j) < ε := fun y =>
    (denseRange_denseSeq ℂ).exists_dist_lt y hε
  let j : ℂ → ℕ := fun y => Nat.find (hj y)
  have hjm : Measurable j := measurable_find hj fun k =>
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hjc : ∀ k, Continuous fun q : ℂ × ℝ =>
      joinCurve (L k) ε (η k) (q.1 - denseSeq ℂ k) q.2 := fun k => by
    have := (hη k).lip.continuous
    unfold joinCurve
    fun_prop
  let G : ℕ → ℂ → TimedPath := fun k y =>
    (L k + ε, ⟨fun t : I => joinCurve (L k) ε (η k) (y - denseSeq ℂ k) ((L k + ε) * t),
      (hjc k).comp (by fun_prop : Continuous fun t : I => (y, (L k + ε) * (t : ℝ)))⟩)
  have hG : ∀ k, Continuous (G k) := fun k => by
    refine continuous_const.prodMk ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (hjc k).comp (by fun_prop : Continuous fun q : ℂ × I => (q.1, (L k + ε) * (q.2 : ℝ)))
  let Ψ : ℂ → TimedPath := fun y => G (j y) y
  have hΨ : Measurable Ψ := by
    have h1 : Measurable fun q : ℕ × ℂ => G q.1 q.2 :=
      measurable_from_prod_countable_right fun k => (hG k).measurable
    exact h1.comp (hjm.prodMk measurable_id)
  have hcurve : ∀ y, IsCurve x₀ (L (j y) + ε)
      (joinCurve (L (j y)) ε (η (j y)) (y - denseSeq ℂ (j y))) y := fun y => by
    have h2 : ‖y - denseSeq ℂ (j y)‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (Nat.find_spec (hj y)).le
    simpa using isCurve_joinCurve (hη (j y)) hε h2
  have hΨr : ∀ y, Ψ y = rescale _ _ (hcurve y).lip.continuous := fun y => rfl
  have hdist : ∀ y, weightDist w x₀ (denseSeq ℂ (j y)) ≤ weightDist w x₀ y + weightBound w * ε :=
    fun y => by
      have h1 := abs_weightDist_sub_le w x₀ convex_univ (fun z _ => weight_le w z)
        (mem_univ (denseSeq ℂ (j y))) (mem_univ y)
      have h2 : ‖denseSeq ℂ (j y) - y‖ ≤ ε := by
        rw [← dist_eq_norm, dist_comm]; exact (Nat.find_spec (hj y)).le
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg (weightBound w))
      linarith [(abs_le.1 h1).2]
  have hcostΨ : ∀ y, pathCost w (Ψ y) ≤ weightDist w x₀ y + ε * (1 + 2 * weightBound w) :=
    fun y => by
      rw [hΨr, pathCost_rescale]
      have h2 : ‖y - denseSeq ℂ (j y)‖ ≤ ε := by
        rw [← dist_eq_norm]; exact (Nat.find_spec (hj y)).le
      have h3 := cost_joinCurve_le (w := w) (hη (j y)) hε h2 fun t _ => weight_le w _
      linarith [hcost (j y), hdist y]
  have hdc := continuous_weightDist w x₀
  have hae : ∀ᵐ y ∂μ, y ∈ K := by rwa [ae_iff]
  have hint : Integrable (weightDist w x₀) μ := by
    have h1 : IntegrableOn (weightDist w x₀) K μ := hdc.continuousOn.integrableOn_compact hK
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h1
  refine ⟨μ.map Ψ, ⟨(Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · exact (ae_map_iff (p := (· ∈ goodPaths x₀)) hΨ.aemeasurable
      (isClosed_goodPaths x₀).measurableSet).2
      (Eventually.of_forall fun y => (rescale_mem (hcurve y)).1)
  · rw [Measure.map_map continuous_endpoint.measurable hΨ]
    convert Measure.map_id (μ := μ)
    ext1 y
    exact (rescale_mem (hcurve y)).2
  · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hdc.continuousOn
    refine ⟨(D + weightBound w * ε + ε) / c + ε, ?_⟩
    rw [ae_map_iff hΨ.aemeasurable (measurableSet_le measurable_fst measurable_const)]
    filter_upwards [hae] with y hy
    change L (j y) + ε ≤ _
    have h1 : c * L (j y) ≤ cost w (L (j y)) (η (j y)) := by
      have h2 : L (j y) * c = ∫ _ in (0 : ℝ)..L (j y), c := by simp
      rw [mul_comm, h2]
      exact intervalIntegral.integral_mono_on (hη _).nonneg (by simp)
        (intervalIntegrable_weight w (hη _).lip.continuous _ _) fun s _ => hw _
    have h3 := (le_abs_self _).trans (hD y hy)
    gcongr
    rw [le_div_iff₀ hc]
    linarith [hcost (j y), hdist y]
  · rw [integral_map hΨ.aemeasurable (continuous_pathCost w).aestronglyMeasurable]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y => pathCost_nonneg w ?_)
      (hint.add (integrable_const _)) (Eventually.of_forall hcostΨ)).trans (le_of_eq ?_)
    · exact (hcurve y).nonneg
    · simp only [Pi.add_apply]
      rw [integral_add hint (integrable_const _)]; simp

variable {X : ℂ → ℂ}

lemma integrable_weight_field (hX : IsTransportField K x₀ μ X) (w : ℂ →ᵇ ℝ≥0) :
    Integrable fun z => (w z : ℝ) * ‖X z‖ :=
  hX.integrable.norm.bdd_mul (c := weightBound w) (continuous_weight w).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa using weight_le w z)

/-- The bound for one weight. -/
lemma exists_plan_weight (hK : IsCompact K) (hx₀ : x₀ ∈ K) [IsProbabilityMeasure μ]
    (hμ : μ Kᶜ = 0) (hX : IsTransportField K x₀ μ X) (w : ℂ →ᵇ ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsPlan x₀ μ P ∧ ∫ p, pathCost w p ∂P ≤ (∫ z, (w z : ℝ) * ‖X z‖) + ε := by
  set J := ∫ z, ‖X z‖ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let d : ℝ≥0 := ⟨ε / (2 * (J + 1)), by positivity⟩
  have hd : 0 < (d : ℝ) := by change 0 < ε / (2 * (J + 1)); positivity
  let v : ℂ →ᵇ ℝ≥0 := w + BoundedContinuousFunction.const ℂ d
  have hv : ∀ z, (v z : ℝ) = w z + d := fun z => by simp [v]
  have hB : 0 < 1 + 2 * (weightBound v : ℝ) := by positivity
  obtain ⟨P, hP, h1⟩ := exists_plan_near_weightDist (x₀ := x₀) hK hμ v hd
    (fun z => by rw [hv]; linarith [NNReal.coe_nonneg (w z)])
    (ε := ε / 2 / (1 + 2 * weightBound v)) (by positivity)
  refine ⟨P, hP, ?_⟩
  have h2 := integral_weightDist_le hK hx₀ hμ hX v
  have h3 : ∫ z, (v z : ℝ) * ‖X z‖ = (∫ z, (w z : ℝ) * ‖X z‖) + d * J := by
    simp_rw [hv, add_mul]
    rw [integral_add (integrable_weight_field hX w) (hX.integrable.norm.const_mul _),
      integral_const_mul]
  have h4 : (d : ℝ) * J ≤ ε / 2 := by
    change ε / (2 * (J + 1)) * J ≤ ε / 2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h5 : ∫ p, pathCost w p ∂P ≤ ∫ p, pathCost v p ∂P := by
    refine integral_mono_ae (hP.integrable w) (hP.integrable v) ?_
    filter_upwards [hP.good] with p hp
    refine mul_le_mul_of_nonneg_left ?_ hp.1
    exact integral_mono (integrable_weight_path w _) (integrable_weight_path v _) fun t => by
      simp only [hv]; linarith
  rw [div_mul_cancel₀ _ hB.ne'] at h1
  linarith

/-- The bound for finitely many weights. -/
lemma exists_plan_finite (hK : IsCompact K) (hx₀ : x₀ ∈ K) [IsProbabilityMeasure μ]
    (hμ : μ Kᶜ = 0) (hX : IsTransportField K x₀ μ X) {ι : Type*} [Fintype ι]
    (w : ι → ℂ →ᵇ ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsPlan x₀ μ P ∧
      ∀ i, ∫ p, pathCost (w i) p ∂P ≤ (∫ z, (w i z : ℝ) * ‖X z‖) + ε := by
  classical
  let b : ι → ℝ := fun i => (∫ z, (w i z : ℝ) * ‖X z‖) + ε
  let S : Set (ι → ℝ) := {v | ∃ P, IsPlan x₀ μ P ∧ ∀ i, ∫ p, pathCost (w i) p ∂P < v i}
  by_cases hbS : b ∈ S
  · obtain ⟨P, hP, h⟩ := hbS
    exact ⟨P, hP, fun i => (h i).le⟩
  exfalso
  have hSo : IsOpen S := by
    have : S = ⋃ P ∈ {P | IsPlan x₀ μ P}, univ.pi fun i => Ioi (∫ p, pathCost (w i) p ∂P) := by
      ext v; simp [S]
    rw [this]
    exact isOpen_biUnion fun P _ => isOpen_set_pi finite_univ fun i _ => isOpen_Ioi
  have hSc : Convex ℝ S := by
    rintro u ⟨P, hP, hu⟩ v ⟨Q, hQ, hv⟩ a a' ha ha' haa
    have h1 : a.toNNReal + a'.toNNReal = 1 := by
      rw [← Real.toNNReal_add ha ha', haa, Real.toNNReal_one]
    refine ⟨_, hP.convexComb hQ h1, fun i => ?_⟩
    rw [integral_add_measure ((hP.integrable _).smul_measure_nnreal)
      ((hQ.integrable _).smul_measure_nnreal), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    change (a.toNNReal : ℝ) * _ + (a'.toNNReal : ℝ) * _ < a * u i + a' * v i
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ ha']
    rcases ha.eq_or_lt with h0 | h0
    · subst h0
      have : a' = 1 := by linarith
      subst this
      simpa using hv i
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu i) h0)
        (mul_le_mul_of_nonneg_left (hv i).le ha')
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hSc hSo hbS
  let l : ι → ℝ := fun i => f (Pi.single i 1)
  have hfl : ∀ v, f v = ∑ i, l i * v i := fun v => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext k; simp [Pi.single_apply, eq_comm]
  obtain ⟨P₀, hP₀, -⟩ := exists_plan_weight hK hx₀ hμ hX 0 one_pos
  have hl : ∀ i, 0 ≤ l i := fun i => by
    by_contra hneg
    push Not at hneg
    let v : ι → ℝ := fun k => ∫ p, pathCost (w k) p ∂P₀ + 1
    set t := (f b - f v) / l i with ht
    have h1 : v + max t 0 • Pi.single i 1 ∈ S := ⟨P₀, hP₀, fun k => by
      have : 0 ≤ (max t 0 • (Pi.single i 1 : ι → ℝ)) k := by
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp
      simp only [Pi.add_apply, v]
      linarith⟩
    have h2 := hf _ h1
    rw [map_add, map_smul, smul_eq_mul] at h2
    have h3 : max t 0 * l i ≤ t * l i := mul_le_mul_of_nonpos_right (le_max_left _ _) hneg.le
    rw [ht, div_mul_cancel₀ _ hneg.ne] at h3
    change _ < f v + _ * l i at h2
    rw [ht] at h2
    linarith
  set Λ := ∑ i, l i with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ => hl i
  set ε' := if Λ = 0 then 1 else ε * Λ / (1 + Λ) with hε'
  have hε'0 : 0 < ε' := by
    rw [hε']
    split_ifs with h
    · exact one_pos
    · have : 0 < Λ := lt_of_le_of_ne hΛ0 (Ne.symm h)
      positivity
  let W : ℂ →ᵇ ℝ≥0 := ∑ i, (l i).toNNReal • w i
  obtain ⟨P, hP, h1⟩ := exists_plan_weight hK hx₀ hμ hX W hε'0
  have h2 : (∑ i, l i * ∫ p, pathCost (w i) p ∂P) = ∫ p, pathCost W p ∂P := by
    simp_rw [W, pathCost_sum]
    rw [integral_finsetSum _ fun i _ => (hP.integrable _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, Real.coe_toNNReal _ (hl i)]
  have h3 : ∫ z, (W z : ℝ) * ‖X z‖ = ∑ i, l i * ∫ z, (w i z : ℝ) * ‖X z‖ := by
    have : ∀ z, (W z : ℝ) * ‖X z‖ = ∑ i, l i * ((w i z : ℝ) * ‖X z‖) := fun z => by
      have h4 : (W z : ℝ) = ∑ i, l i * (w i z : ℝ) := by
        simp only [W]
        rw [BoundedContinuousFunction.sum_apply]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((l i).toNNReal : ℝ) * _ = _
        rw [Real.coe_toNNReal _ (hl i)]
        rfl
      rw [h4, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => (integrable_weight_field hX _).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h4 := hf (fun i => ∫ p, pathCost (w i) p ∂P + ε') ⟨P, hP, fun i => by linarith⟩
  rw [hfl, hfl] at h4
  simp only [b, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h4
  rw [h2, ← h3, ← hΛ] at h4
  by_cases h0 : Λ = 0
  · have h5 : ∀ i, l i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hl i).1 h0 i (Finset.mem_univ i)
    have h6 : ∀ v, f v = 0 := fun v => by rw [hfl]; simp [h5]
    have h7 := hf (fun i => ∫ p, pathCost (w i) p ∂P + ε') ⟨P, hP, fun i => by linarith⟩
    rw [h6, h6] at h7
    exact lt_irrefl _ h7
  · have h5 : ε' * (1 + Λ) = ε * Λ := by
      rw [hε', ite_eq_right h0]; field_simp
    linarith

end oneWeight

/-! ### Passage to the limit -/

/-- The good paths with a bounded Lipschitz constant form a compact set. -/
lemma isCompact_goodPaths_le (x₀ : ℂ) (r : ℝ) : IsCompact (goodPaths x₀ ∩ {p | p.1 ≤ r}) := by
  let S : Set C(I, ℂ) := {γ | LipschitzWith r.toNNReal γ ∧ γ 0 = x₀}
  have hS : IsCompact S := by
    refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
    · have h1 : ContinuousMap.toFun '' S = {f : I → ℂ | (∀ s t, dist (f s) (f t) ≤
          (r.toNNReal : ℝ) * dist s t) ∧ f 0 = x₀} := by
        ext f
        constructor
        · rintro ⟨γ, hγ, rfl⟩
          exact ⟨fun s t => hγ.1.dist_le_mul s t, hγ.2⟩
        · rintro ⟨h, h0⟩
          have h' : LipschitzWith r.toNNReal f := LipschitzWith.of_dist_le_mul h
          exact ⟨⟨f, h'.continuous⟩, ⟨h', h0⟩, rfl⟩
      rw [h1]
      refine (isCompact_univ_pi fun _ : I => isCompact_closedBall x₀ (r.toNNReal : ℝ)).of_isClosed_subset
        ?_ ?_
      · have : {f : I → ℂ | (∀ s t, dist (f s) (f t) ≤ (r.toNNReal : ℝ) * dist s t) ∧ f 0 = x₀} =
            (⋂ s : I, ⋂ t : I, {f | dist (f s) (f t) ≤ (r.toNNReal : ℝ) * dist s t}) ∩
              {f | f 0 = x₀} := by
          ext f
          simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
        rw [this]
        refine IsClosed.inter (isClosed_iInter fun s => isClosed_iInter fun t => ?_) ?_
        · exact isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
        · exact isClosed_eq (continuous_apply 0) continuous_const
      · rintro f ⟨h, h0⟩ t -
        rw [mem_closedBall, ← h0]
        refine (h t 0).trans (mul_le_of_le_one_right (NNReal.coe_nonneg _) ?_)
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith [t.2.1, t.2.2, (0 : I).2.1, (0 : I).2.2,
          (rfl : ((0 : I) : ℝ) = 0)]
    · exact (LipschitzWith.uniformEquicontinuous (fun γ : S => ((γ : C(I, ℂ)) : I → ℂ)) r.toNNReal
        fun γ => γ.2.1).equicontinuous
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := r)).prod hS).of_isClosed_subset
    ((isClosed_goodPaths x₀).inter (isClosed_le continuous_fst continuous_const)) ?_
  rintro p ⟨⟨h0, h1, h2⟩, h3⟩
  exact ⟨⟨h0, h3⟩, h1.weaken (Real.toNNReal_le_toNNReal h3), h2⟩

/-- Comparison of finite measures by bounded continuous functions. -/
lemma measure_le_of_lintegral_le {ν ρ : Measure ℂ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ∀ w : ℂ →ᵇ ℝ≥0, ∫⁻ z, w z ∂ν ≤ ∫⁻ z, w z ∂ρ) : ν ≤ ρ := by
  have hcl : ∀ F : Set ℂ, IsClosed F → ν F ≤ ρ F := fun F hF =>
    ge_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ρ) fun n =>
      (HasOuterApproxClosed.measure_le_lintegral hF ν n).trans (h _)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν A)]
  exact iSup₂_le fun F hFA => iSup_le fun hF => (hcl F hF).trans (measure_mono hFA)

/-- The weighted cost, cut off at `m`. -/
noncomputable def cutCost (w : ℂ →ᵇ ℝ≥0) (m : ℕ) : TimedPath →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => min (pathCost w p).toNNReal m,
      (continuous_real_toNNReal.comp (continuous_pathCost w)).min continuous_const⟩ m fun p q => by
    have h1 : ((min (pathCost w p).toNNReal m : ℝ≥0) : ℝ) ≤ m := by
      exact_mod_cast min_le_right _ _
    have h2 : ((min (pathCost w q).toNNReal m : ℝ≥0) : ℝ) ≤ m := by
      exact_mod_cast min_le_right _ _
    change dist (min (pathCost w p).toNNReal (m : ℝ≥0)) (min (pathCost w q).toNNReal m) ≤ m
    rw [NNReal.dist_eq, abs_le]
    constructor <;> linarith [NNReal.coe_nonneg (min (pathCost w p).toNNReal (m : ℝ≥0)),
      NNReal.coe_nonneg (min (pathCost w q).toNNReal (m : ℝ≥0))]

lemma iSup_cutCost (w : ℂ →ᵇ ℝ≥0) (P : Measure TimedPath) :
    ∫⁻ p, ENNReal.ofReal (pathCost w p) ∂P = ⨆ m, ∫⁻ p, (cutCost w m p : ℝ≥0∞) ∂P := by
  rw [← lintegral_iSup]
  · refine lintegral_congr fun p => le_antisymm ?_ ?_
    · obtain ⟨m, hm⟩ := exists_nat_ge (pathCost w p).toNNReal
      refine le_iSup_of_le m (le_of_eq ?_)
      change ((pathCost w p).toNNReal : ℝ≥0∞) = ((min (pathCost w p).toNNReal m : ℝ≥0) : ℝ≥0∞)
      rw [min_eq_left hm]
    · exact iSup_le fun m => ENNReal.coe_le_coe.2 (min_le_left _ _)
  · exact fun m => (cutCost w m).continuous.measurable.coe_nnreal_ennreal
  · intro m n hmn p
    refine ENNReal.coe_le_coe.2 (min_le_min_left _ ?_)
    exact_mod_cast hmn

lemma pathCost_one (p : TimedPath) :
    pathCost (BoundedContinuousFunction.const ℂ 1) p = p.1 := by
  simp [pathCost]

section limit

variable {K : Set ℂ} {x₀ : ℂ} {μ : Measure ℂ} {X : ℂ → ℂ}

/-- One law that satisfies the bounds for all weights. -/
lemma exists_plan_all (hK : IsCompact K) (hx₀ : x₀ ∈ K) [IsProbabilityMeasure μ]
    (hμ : μ Kᶜ = 0) (hX : IsTransportField K x₀ μ X) :
    ∃ P : Measure TimedPath, IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p ∈ goodPaths x₀) ∧
      P.map (fun p => p.2 1) = μ ∧
      ∀ w : ℂ →ᵇ ℝ≥0, ∫⁻ p, ENNReal.ofReal (pathCost w p) ∂P ≤
        ENNReal.ofReal (∫ z, (w z : ℝ) * ‖X z‖) := by
  classical
  let b : (ℂ →ᵇ ℝ≥0) → ℝ := fun w => ∫ z, (w z : ℝ) * ‖X z‖
  have hb : ∀ w, 0 ≤ b w := fun w =>
    integral_nonneg fun z => mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  let one : ℂ →ᵇ ℝ≥0 := BoundedContinuousFunction.const ℂ 1
  let C : ℝ≥0 := (b one + 1).toNNReal
  have hC : (C : ℝ) = b one + 1 := Real.coe_toNNReal _ (by linarith [hb one])
  let u : ℕ → ℝ≥0 := fun n => C / ((n : ℝ≥0) + 1)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C : ℝ)
    rw [mul_zero] at h1
    rw [← NNReal.tendsto_coe]
    refine h1.congr fun n => ?_
    simp [u, div_eq_mul_inv]
  let Kn : ℕ → Set TimedPath := fun n => goodPaths x₀ ∩ {p | p.1 ≤ (n : ℝ) + 1}
  have hKn : ∀ n, IsCompact (Kn n) := fun n => isCompact_goodPaths_le x₀ _
  let μ' : ProbabilityMeasure ℂ := ⟨μ, inferInstance⟩
  have hcompact := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hKn
    (Or.inl inferInstance)).inter_right (t := {P : ProbabilityMeasure TimedPath |
      ProbabilityMeasure.map P (fun p : TimedPath => p.2 1) = μ'})
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_endpoint) continuous_const)
  let T : (ℂ →ᵇ ℝ≥0) × ℕ → Set (ProbabilityMeasure TimedPath) := fun i => ⋂ m : ℕ,
    {P | ∫⁻ p, (cutCost i.1 m p : ℝ≥0∞) ∂(P : Measure TimedPath) ≤
      ENNReal.ofReal (b i.1 + 1 / ((i.2 : ℝ) + 1))}
  have hT : ∀ i, IsClosed (T i) := fun i => isClosed_iInter fun m => by
    refine isClosed_le ?_ continuous_const
    exact (FiniteMeasure.continuous_lintegral_boundedContinuousFunction (cutCost i.1 m)).comp
      ProbabilityMeasure.toFiniteMeasure_continuous
  obtain ⟨P, ⟨hP1, hP2⟩, hP3⟩ := hcompact.inter_iInter_nonempty T hT fun s => by
    let v : Option s → ℂ →ᵇ ℝ≥0 := fun o => o.elim one fun i => i.1.1
    let N := s.sup Prod.snd
    have hε : 0 < 1 / ((N : ℝ) + 1) := by positivity
    obtain ⟨P, hP, h⟩ := exists_plan_finite hK hx₀ hμ hX v hε
    have hprob := hP.prob
    have hcost : ∀ o, ∫⁻ p, ENNReal.ofReal (pathCost (v o) p) ∂P ≤
        ENNReal.ofReal (b (v o) + 1 / ((N : ℝ) + 1)) := fun o => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hP.integrable _)
        (hP.good.mono fun p hp => pathCost_nonneg _ hp.1)]
      exact ENNReal.ofReal_le_ofReal (h o)
    refine ⟨⟨P, hprob⟩, ⟨fun n => ?_, ?_⟩, ?_⟩
    · have h0 := hcost none
      have hv0 : v none = one := rfl
      simp only [hv0, one, pathCost_one] at h0
      have h1 : P (Kn n)ᶜ ≤ P {p | ENNReal.ofReal ((n : ℝ) + 1) ≤ ENNReal.ofReal p.1} := by
        refine measure_mono_ae ?_
        filter_upwards [hP.good] with p hp hpn
        have : ¬ p.1 ≤ (n : ℝ) + 1 := fun h => hpn ⟨hp, h⟩
        exact ENNReal.ofReal_le_ofReal (not_le.1 this).le
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have h2 := meas_ge_le_lintegral_div (μ := P) (f := fun p : TimedPath => ENNReal.ofReal p.1)
        (by fun_prop) (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top
      rw [← ENNReal.coe_le_coe]
      refine (le_of_eq (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure
        (⟨P, hprob⟩ : ProbabilityMeasure TimedPath) _)).trans ?_
      refine (h1.trans (h2.trans (ENNReal.div_le_div_right h0 _))).trans ?_
      rw [← ENNReal.ofReal_div_of_pos hn, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : ((u n : ℝ≥0) : ℝ) = (b one + 1) / ((n : ℝ) + 1) := by simp [u, hC]
      rw [h3]
      have h4 : 1 / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      change (b one + _) / _ ≤ _
      gcongr
    · exact Subtype.ext hP.law
    · refine mem_iInter₂.2 fun i hi => mem_iInter.2 fun m => ?_
      have h1 := hcost (some ⟨i, hi⟩)
      rw [iSup_cutCost] at h1
      refine ((le_iSup _ m).trans h1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : i.2 ≤ N := Finset.le_sup (f := Prod.snd) hi
      change b i.1 + _ ≤ _
      gcongr
  refine ⟨P, inferInstance, ?_, congrArg Subtype.val hP2, fun w => ?_⟩
  · have h1 : ∀ n, (P : Measure TimedPath) (goodPaths x₀)ᶜ ≤ u n := fun n => by
      refine (measure_mono (t := (Kn n)ᶜ) (compl_subset_compl.2 inter_subset_left)).trans ?_
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact ENNReal.coe_le_coe.2 (hP1 n)
    have h2 : Tendsto (fun n => (u n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.2 hu
    exact le_antisymm (ge_of_tendsto' h2 h1) zero_le
  · rw [iSup_cutCost]
    refine iSup_le fun m => ?_
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (b w + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (b w))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (b w)
    exact ge_of_tendsto' h1 fun n => mem_iInter.1 (mem_iInter.1 hP3 (w, n)) m

/-- **Proposition 3.** Let `X` be an integrable vector field that vanishes outside the compact set
`K` and satisfies `div X = δ - μ`.  There is a probability measure on the pairs `(L, γ)` such that
almost surely `γ` is Lipschitz with the constant `L` and starts at `x₀`, the end of `γ` has the law
`μ`, and the mean of `L · |{t : γ(t) ∈ A}|` is at most `∫_A |X| dA` for every Borel set `A`. -/
theorem exists_plan (hK : IsCompact K) (hx₀ : x₀ ∈ K) [IsProbabilityMeasure μ]
    (hμ : μ Kᶜ = 0) (hX : IsTransportField K x₀ μ X) :
    ∃ P : Measure TimedPath, IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p ∈ goodPaths x₀) ∧
      P.map (fun p => p.2 1) = μ ∧
      ∀ A : Set ℂ, MeasurableSet A →
        ∫⁻ p, ENNReal.ofReal p.1 * volume {t : I | p.2 t ∈ A} ∂P ≤ ∫⁻ z in A, ‖X z‖ₑ := by
  obtain ⟨P, hP, h1, h2, h3⟩ := exists_plan_all hK hx₀ hμ hX
  refine ⟨P, hP, h1, h2, ?_⟩
  let e : TimedPath × I → ℂ := fun q => q.1.2 q.2
  have he : Measurable e := by
    have : Continuous e := by fun_prop
    exact this.measurable
  have hd : Measurable fun q : TimedPath × I => ENNReal.ofReal q.1.1 := by fun_prop
  let ν : Measure ℂ := ((P.prod volume).withDensity fun q => ENNReal.ofReal q.1.1).map e
  let ρ : Measure ℂ := volume.withDensity fun z => ‖X z‖ₑ
  have hν : ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z, g z ∂ν = ∫⁻ p : TimedPath, ENNReal.ofReal p.1 * (∫⁻ t : I, g (p.2 t)) ∂P := fun g hg => by
    rw [lintegral_map hg he]
    refine (lintegral_withDensity_eq_lintegral_mul _ hd (hg.comp he)).trans ?_
    rw [lintegral_prod _ (hd.mul (hg.comp he)).aemeasurable]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply]
    exact lintegral_const_mul _ (hg.comp p.2.continuous.measurable)
  have hXe : AEMeasurable fun z => ‖X z‖ₑ := hX.integrable.aestronglyMeasurable.enorm
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hX.integrable.2.ne
  have hw : ∀ w : ℂ →ᵇ ℝ≥0, ∫⁻ z, w z ∂ν ≤ ∫⁻ z, w z ∂ρ := fun w => by
    have hwm : Measurable fun z => (w z : ℝ≥0∞) := w.continuous.measurable.coe_nnreal_ennreal
    rw [hν _ hwm, lintegral_withDensity_eq_lintegral_mul₀ hXe hwm.aemeasurable]
    refine (le_of_eq ?_).trans ((h3 w).trans (le_of_eq ?_))
    · refine lintegral_congr fun p => ?_
      rw [pathCost, ENNReal.ofReal_mul' (integral_nonneg fun _ => NNReal.coe_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (integrable_weight_path w p.2)
          (Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
      simp only [ENNReal.ofReal_coe_nnreal]
    · rw [ofReal_integral_eq_lintegral_ofReal (integrable_weight_field hX w)
        (Eventually.of_forall fun z => mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ofReal_norm,
        mul_comm]
      rfl
  have hνf : IsFiniteMeasure ν := ⟨by
    have := hw (BoundedContinuousFunction.const ℂ 1)
    simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_one] at this
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hle := measure_le_of_lintegral_le hw
  intro A hA
  have h4 := hle A
  rw [withDensity_apply _ hA, ← lintegral_indicator_one hA,
    hν _ (measurable_one.indicator hA)] at h4
  refine (le_of_eq (lintegral_congr fun p => ?_)).trans h4
  congr 1
  exact (lintegral_indicator_one (p.2.continuous.measurable hA)).symm

end limit

end NonPeakPointsFinitePaths
