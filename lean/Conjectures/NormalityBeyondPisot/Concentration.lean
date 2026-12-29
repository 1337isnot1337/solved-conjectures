import Conjectures.NormalityBeyondPisot.BranchCount
import Mathlib.Topology.Order.Compact

/-!
# Continuous control of concentration

A continuous function on the space of laws that dominates the mass of small intervals and tends to
zero at atomless laws, and a criterion for the concentration hypothesis of the branch lemma.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- The tent function equal to `1` on `[-r, r]` and `0` outside `(-2 r, 2 r)`. -/
noncomputable def tent (r z : ℝ) : ℝ := max 0 (min 1 (2 - |z| / r))

lemma tent_nonneg (r z : ℝ) : 0 ≤ tent r z := le_max_left _ _

lemma tent_le_one (r z : ℝ) : tent r z ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma continuous_tent (r : ℝ) : Continuous (tent r) := by unfold tent; fun_prop

lemma tent_eq_one {r z : ℝ} (hr : 0 < r) (h : |z| ≤ r) : tent r z = 1 := by
  have : |z| / r ≤ 1 := (div_le_one hr).2 h
  rw [tent, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma tent_eq_zero {r z : ℝ} (hr : 0 < r) (h : 2 * r ≤ |z|) : tent r z = 0 := by
  have : 2 ≤ |z| / r := (le_div_iff₀ hr).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The largest smoothed mass of an interval of radius `r`. -/
noncomputable def spreadness (r : ℝ) (L : Law) : ℝ :=
  sSup ((fun v => ∫ y, tent r (y - v) ∂(ofLaw L)) '' Icc (0 : ℝ) 1)

lemma continuous_tent_mean (r : ℝ) :
    Continuous fun q : Law × ℝ => ∫ y, tent r (y - q.2) ∂(ofLaw q.1) :=
  continuous_integral_ofLaw (A := Law × ℝ) (g := fun q => tent r (q.2 - q.1.2))
    ((continuous_tent r).comp (by fun_prop)) continuous_fst

lemma continuous_spreadness (r : ℝ) : Continuous (spreadness r) :=
  IsCompact.continuous_sSup isCompact_Icc (continuous_tent_mean r)

lemma tent_mean_mem (r : ℝ) (L : Law) (v : ℝ) : ∫ y, tent r (y - v) ∂(ofLaw L) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y => tent_nonneg _ _, ?_⟩
  have := abs_mean_le (L := L) (φ := fun y => tent r (y - v)) (C := 1) fun y => by
    rw [abs_of_nonneg (tent_nonneg _ _)]; exact tent_le_one _ _
  exact (le_abs_self _).trans this

lemma bddAbove_tent (r : ℝ) (L : Law) :
    BddAbove ((fun v => ∫ y, tent r (y - v) ∂(ofLaw L)) '' Icc (0 : ℝ) 1) :=
  ⟨1, by rintro _ ⟨v, -, rfl⟩; exact (tent_mean_mem r L v).2⟩

lemma spreadness_mem (r : ℝ) (L : Law) : spreadness r L ∈ Icc (0 : ℝ) 1 :=
  ⟨(tent_mean_mem r L 0).1.trans (le_csSup (bddAbove_tent r L) ⟨0, by simp, rfl⟩),
    csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨v, -, rfl⟩; exact (tent_mean_mem r L v).2)⟩

lemma integrable_tent (r v : ℝ) (L : Law) : Integrable (fun y => tent r (y - v)) (ofLaw L) :=
  Integrable.of_bound ((continuous_tent r).comp (by fun_prop)).aestronglyMeasurable 1
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (tent_nonneg _ _)]; exact tent_le_one _ _)

lemma conc_le_spreadness {r : ℝ} (hr : 0 < r) (L : Law) : conc r L ≤ ENNReal.ofReal (spreadness r L) := by
  refine iSup₂_le fun v hv => ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (le_csSup (bddAbove_tent r L) ⟨v, hv, rfl⟩)
  rw [← integral_indicator_one measurableSet_Icc]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) (integrable_tent r v L)
    fun y => ?_
  by_cases hy : y ∈ Icc (v - r) (v + r)
  · rw [indicator_of_mem hy]
    exact (tent_eq_one hr (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).ge
  · rw [indicator_of_notMem hy]; exact tent_nonneg _ _

/-- At an atomless law the spreadness tends to zero with the radius. -/
lemma tendsto_spreadness {L : Law} (hL : NullSingletonClass (ofLaw L)) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) : Tendsto (fun n => spreadness (r n) L) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  -- each point has a neighbourhood of small mass
  have h1 : ∀ v : ℝ, ∃ δ > 0, (ofLaw L).real (Icc (v - δ) (v + δ)) < ε / 2 := by
    intro v
    have hlim : Tendsto (fun n : ℕ => ofLaw L (Icc (v - 1 / ((n : ℝ) + 1)) (v + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (ofLaw L (⋂ n : ℕ, Icc (v - 1 / ((n : ℝ) + 1)) (v + 1 / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun n => measurableSet_Icc.nullMeasurableSet) ?_
        ⟨0, measure_ne_top _ _⟩
      intro n m hnm
      have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hint : (⋂ n : ℕ, Icc (v - 1 / ((n : ℝ) + 1)) (v + 1 / ((n : ℝ) + 1))) = {v} := by
      ext y
      simp only [mem_iInter, mem_Icc, mem_singleton_iff]
      constructor
      · intro h
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        refine le_antisymm ?_ ?_
        · have := ge_of_tendsto' (h0.const_add v) fun n => (h n).2
          linarith
        · have := le_of_tendsto' (h0.const_sub v) fun n => (h n).1
          linarith
      · rintro rfl n
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        constructor <;> linarith
    rw [hint, measure_singleton] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 2)))).exists
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  choose δ hδ hδm using h1
  obtain ⟨t, -, ht⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.elim_nhds_subcover
    (fun v => Ioo (v - δ v / 2) (v + δ v / 2)) fun v _ =>
      Ioo_mem_nhds (by linarith [hδ v]) (by linarith [hδ v])
  have htne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := ht (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    simp at this
  set ρ := t.inf' htne δ with hρ
  have hρ0 : 0 < ρ := (Finset.lt_inf'_iff _).2 fun v _ => hδ v
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds (by positivity : 0 < ρ / 4)))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (spreadness_mem _ _).1]
  refine lt_of_le_of_lt (b := ε / 2) (csSup_le ⟨_, 0, by simp, rfl⟩ ?_) (by linarith)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 (ht hv)
  have h2 : ρ ≤ δ w := Finset.inf'_le _ hw
  have h3 := hn₀ n hn
  refine le_trans ?_ (hδm w).le
  rw [← integral_indicator_one measurableSet_Icc]
  refine integral_mono (integrable_tent _ v L) ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
    fun y => ?_
  by_cases hy : y ∈ Icc (w - δ w) (w + δ w)
  · rw [indicator_of_mem hy]; exact tent_le_one _ _
  · rw [indicator_of_notMem hy]
    refine (tent_eq_zero (hr n) ?_).le
    by_contra h4
    have h5 := abs_lt.1 (not_le.1 h4)
    exact hy ⟨by linarith [hvw.1, h5.1], by linarith [hvw.2, h5.2]⟩

/-- The spreadness as a bounded continuous function. -/
noncomputable def spreadTestFn (r : ℝ) : Law →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (spreadness r) (continuous_spreadness r) 1 fun L => by
    rw [Real.norm_of_nonneg (spreadness_mem r L).1]; exact (spreadness_mem r L).2

/-- **The concentration hypothesis from domination.** If the averaged laws of the conditional laws
are asymptotically dominated by a multiple of a law carried by atomless probabilities, the
hypothesis on concentration in the branch lemma holds. -/
theorem diffuse_of_dominated {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {u : ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {Lam : ℕ → ℕ → Ω → Law} (hLam : ∀ q k, Measurable (Lam q k))
    {D : Measure Law} [IsProbabilityMeasure D] (hD : ∀ᵐ L ∂D, NullSingletonClass (ofLaw L)) {C : ℝ}
    (hdom : ∀ q : ℕ, ∀ g : Law →ᵇ ℝ, (∀ L, 0 ≤ g L) → ∀ η > 0, ∀ᶠ N : ℕ in atTop,
      avg κ N u (fun k ω => g (Lam q k ω)) ≤ C * ∫ L, g L ∂D + η) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ => ⨆ q : ℕ, limsup (fun N : ℕ =>
      (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, κ u {ω | ENNReal.ofReal ε ≤
        conc (a * (b⁻¹) ^ L) (Lam q (k + 1) ω)}) atTop) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  set r : ℕ → ℝ := fun L => a * (b⁻¹) ^ L with hr
  have hr0 : ∀ L, 0 < r L := fun L => by positivity
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ b⁻¹) (inv_lt_one_of_one_lt₀ hb)).const_mul a
    rwa [mul_zero] at this
  -- the integral of the spreadness tends to zero
  have hI : Tendsto (fun L => ∫ Λ, spreadness (r L) Λ ∂D) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := D) (F := fun L Λ => spreadness (r L) Λ)
      (f := fun _ => 0) (fun _ => 1) (fun L => (continuous_spreadness _).aestronglyMeasurable)
      (integrable_const _) (fun L => Eventually.of_forall fun Λ => by
        rw [Real.norm_of_nonneg (spreadness_mem _ _).1]; exact (spreadness_mem _ _).2)
      (hD.mono fun Λ hΛ => tendsto_spreadness hΛ hr0 hrlim)
    simpa using this
  have hbound : ∀ L q, limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N,
      κ u {ω | ENNReal.ofReal ε ≤ conc (r L) (Lam q (k + 1) ω)}) atTop
      ≤ ENNReal.ofReal (ε⁻¹ * (C * ∫ Λ, spreadness (r L) Λ ∂D)) := by
    intro L q
    have hstep : ∀ η > 0, limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N,
        κ u {ω | ENNReal.ofReal ε ≤ conc (r L) (Lam q (k + 1) ω)}) atTop
        ≤ ENNReal.ofReal (ε⁻¹ * (C * ∫ Λ, spreadness (r L) Λ ∂D + η)) := by
      intro η hη
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hdom q (spreadTestFn (r L)) (fun Λ => (spreadness_mem _ Λ).1) η hη,
        eventually_gt_atTop 0] with N hN hN0
      have hmk : ∀ k, κ u {ω | ENNReal.ofReal ε ≤ conc (r L) (Lam q (k + 1) ω)}
          ≤ ENNReal.ofReal (ε⁻¹ * ∫ ω, spreadness (r L) (Lam q (k + 1) ω) ∂(κ u)) := by
        intro k
        have hi : Integrable (fun ω => spreadness (r L) (Lam q (k + 1) ω)) (κ u) :=
          Integrable.of_bound ((continuous_spreadness _).measurable.comp (hLam q (k + 1))).aestronglyMeasurable
            1 (Eventually.of_forall fun ω => by
              rw [Real.norm_of_nonneg (spreadness_mem _ _).1]; exact (spreadness_mem _ _).2)
        have h1 := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω => (spreadness_mem (r L) (Lam q (k + 1) ω)).1) hi ε
        have h2 : (κ u).real {ω | ε ≤ spreadness (r L) (Lam q (k + 1) ω)}
            ≤ ε⁻¹ * ∫ ω, spreadness (r L) (Lam q (k + 1) ω) ∂(κ u) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]; exact h1
        refine (measure_mono fun ω hω => ?_).trans
          ((ofReal_measureReal (μ := κ u)).symm.le.trans (ENNReal.ofReal_le_ofReal h2))
        exact (ENNReal.ofReal_le_ofReal_iff (spreadness_mem _ _).1).1
          (le_trans hω (conc_le_spreadness (hr0 L) _))
      have hint0 : ∀ k, 0 ≤ ε⁻¹ * ∫ ω, spreadness (r L) (Lam q (k + 1) ω) ∂(κ u) := fun k =>
        mul_nonneg (by positivity) (integral_nonneg fun ω => (spreadness_mem _ _).1)
      refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hmk k) _).trans ?_
      have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hint0 k, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos hN1, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
    have hc : Tendsto (fun η : ℝ => ENNReal.ofReal (ε⁻¹ * (C * ∫ Λ, spreadness (r L) Λ ∂D + η)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (ε⁻¹ * (C * ∫ Λ, spreadness (r L) Λ ∂D + 0)))) := by
      refine ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hc
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with η hη using hstep η hη
  have hz : Tendsto (fun L => ENNReal.ofReal (ε⁻¹ * (C * ∫ Λ, spreadness (r L) Λ ∂D))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((hI.const_mul C).const_mul ε⁻¹)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le)
    fun L => iSup_le fun q => hbound L q

end NormalityBeyondPisot
