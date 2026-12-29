import Conjectures.EffectiveSelfSimilarNormality.Conditional

/-!
# Exponential sums along the orbit
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped Finset ENNReal

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

lemma continuous_pt (hr : Contracting r) : Continuous (pt r t) := by
  obtain ⟨c, -, hc0, hc1, -, hc, -, -⟩ := exists_code_bounds hr t
  have hs : ∀ n, Continuous fun ω : Code m => scale r ω n := fun n => by
    unfold scale
    exact continuous_finsetProd _ fun i _ => (continuous_of_discreteTopology).comp (continuous_apply i)
  refine continuous_tsum (u := fun n => c ^ n * ∑ j, |t j|)
    (fun n => (hs n).mul ((continuous_of_discreteTopology (f := t)).comp (continuous_apply n)))
    ((summable_geometric_of_lt_one hc0.le hc1).mul_right _) fun n ω => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hc ω n) (single_le_sum (f := fun j => |t j|) (fun j _ => abs_nonneg _) (mem_univ _))
    (abs_nonneg _) (pow_nonneg hc0.le n)

/-- A property of almost every code that depends on the coded point holds at almost every point. -/
lemma ae_of_ae_code (h : IsSelfSimilar μ p r t) {q : ℝ → Prop}
    (hq : ∀ᵐ ω ∂codeLaw p, q (pt r t ω)) : ∀ᵐ x ∂μ, q x := by
  have hP := h.weights.isProbabilityMeasure_code
  obtain ⟨s, hs, hsm, hsq⟩ := hq.exists_measurable_mem
  have hs1 : codeLaw p s = 1 := (prob_compl_eq_zero_iff hsm).1 hs
  have hk : ∀ n : ℕ, ∃ C ⊆ s, IsCompact C ∧ codeLaw p s < codeLaw p C + ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => hsm.exists_isCompact_lt_add (measure_ne_top _ _) (by simp)
  choose C hCs hC hCm using hk
  have hU : MeasurableSet (⋃ n, pt r t '' C n) :=
    MeasurableSet.iUnion fun n => ((hC n).image (continuous_pt h.contracting)).measurableSet
  have hU1 : μ (⋃ n, pt r t '' C n) = 1 := by
    have hμ := h.prob
    refine le_antisymm prob_le_one ?_
    have h1 : ∀ n : ℕ, 1 ≤ μ (⋃ n, pt r t '' C n) + ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
      refine hs1.symm.le.trans ((hCm n).le.trans ?_)
      refine add_le_add ?_ le_rfl
      conv_rhs => rw [← h.map_pt, Measure.map_apply (measurable_pt r t) hU]
      exact measure_mono fun ω hω => Set.mem_iUnion.2 ⟨n, ω, hω, rfl⟩
    have h2 : Tendsto (fun n : ℕ => μ (⋃ n, pt r t '' C n) + ((n : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (μ (⋃ n, pt r t '' C n) + 0)) := by
      refine Tendsto.const_add _ ?_
      have h3 := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      refine h3.congr fun n => ?_
      simp
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 h1
  have hμ := h.prob
  have h3 : ∀ᵐ x ∂μ, x ∈ ⋃ n, pt r t '' C n := (prob_compl_eq_zero_iff hU).2 hU1
  filter_upwards [h3] with x hx
  obtain ⟨n, ω, hω, rfl⟩ := Set.mem_iUnion.1 hx
  exact hsq ω (hCs n hω)

/-- The conditional average of a phase that is almost linear on the cylinder. -/
lemma norm_condAvg_le_ft (h : IsSelfSimilar μ p r t) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (τ : Code m → ℕ) (ω : Code m) {γ E : ℝ}
    (hE : ∀ ω', |Φ (pt r t (splice ω (τ ω) ω')) - Φ (pt r t ω)
      - γ * (pt r t (splice ω (τ ω) ω') - pt r t ω)| ≤ E) :
    ‖condAvg p τ (fun ω => ex (Φ (pt r t ω))) ω‖
      ≤ ‖ft μ (γ * scale r ω (τ ω))‖ + 2 * Real.pi * E := by
  have hP := h.weights.isProbabilityMeasure_code
  set n := τ ω
  set x := pt r t ω
  have hz : ∀ ω', pt r t (splice ω n ω') = PisotRajchmanNormality.trans r t ω n
      + scale r ω n * pt r t ω' := fun ω' => pt_splice h.contracting t ω ω' n
  have hzm : Measurable fun ω' => pt r t (splice ω n ω') := by
    simp only [hz]
    exact ((measurable_pt r t).const_mul _).const_add _
  set y := Φ x + γ * (PisotRajchmanNormality.trans r t ω n - x)
  have hlin : ∫ ω', ex (Φ x + γ * (pt r t (splice ω n ω') - x)) ∂codeLaw p
      = ex y * ft μ (γ * scale r ω n) := by
    have e1 : ft μ (γ * scale r ω n) = ∫ ω', ex (γ * scale r ω n * pt r t ω') ∂codeLaw p := by
      unfold ft
      conv_lhs => rw [← h.map_pt]
      exact integral_map (measurable_pt r t).aemeasurable
        (continuous_ex.comp (continuous_const_mul _)).aestronglyMeasurable
    rw [e1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
    simp only [← ex_add, hz, y]; congr 1; ring
  have hi1 : Integrable (fun ω' => ex (Φ (pt r t (splice ω n ω')))) (codeLaw p) :=
    Integrable.of_bound (continuous_ex.measurable.comp (hΦ.comp hzm)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_ex _).le)
  have hi2 : Integrable (fun ω' => ex (Φ x + γ * (pt r t (splice ω n ω') - x))) (codeLaw p) :=
    Integrable.of_bound (continuous_ex.measurable.comp
      (((hzm.sub_const x).const_mul γ).const_add _)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_ex _).le)
  have hd : ‖∫ ω', ex (Φ (pt r t (splice ω n ω'))) ∂codeLaw p
      - ∫ ω', ex (Φ x + γ * (pt r t (splice ω n ω') - x)) ∂codeLaw p‖ ≤ 2 * Real.pi * E := by
    rw [← integral_sub hi1 hi2]
    refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * E)
      (ae_of_all _ fun ω' => (norm_ex_sub_le _ _).trans ?_)).trans (by simp)
    gcongr
    rw [← sub_sub]; exact hE ω'
  have h1 := norm_le_norm_add_norm_sub'
    (∫ ω', ex (Φ (pt r t (splice ω n ω'))) ∂codeLaw p)
    (∫ ω', ex (Φ x + γ * (pt r t (splice ω n ω') - x)) ∂codeLaw p)
  rw [hlin, norm_mul, norm_ex, one_mul] at h1
  rw [hlin] at hd
  change ‖∫ ω', ex (Φ (pt r t (splice ω n ω'))) ∂codeLaw p‖ ≤ _
  linarith

/-- A phase that is almost constant on the cylinder. -/
lemma norm_sub_condAvg_le (hp : Weights p) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (τ : Code m → ℕ) (ω : Code m) {E : ℝ}
    (hE : ∀ ω', |Φ (pt r t ω) - Φ (pt r t (splice ω (τ ω) ω'))| ≤ E) :
    ‖ex (Φ (pt r t ω)) - condAvg p τ (fun ω => ex (Φ (pt r t ω))) ω‖ ≤ 2 * Real.pi * E := by
  have hP := hp.isProbabilityMeasure_code
  have hzm : Measurable fun ω' : Code m => pt r t (splice ω (τ ω) ω') :=
    (measurable_pt r t).comp ((measurable_splice (τ ω)).comp measurable_prodMk_left)
  have hi1 : Integrable (fun ω' => ex (Φ (pt r t (splice ω (τ ω) ω')))) (codeLaw p) :=
    Integrable.of_bound (continuous_ex.measurable.comp (hΦ.comp hzm)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_ex _).le)
  have e1 : ex (Φ (pt r t ω)) - condAvg p τ (fun ω => ex (Φ (pt r t ω))) ω
      = ∫ ω', ex (Φ (pt r t ω)) - ex (Φ (pt r t (splice ω (τ ω) ω'))) ∂codeLaw p := by
    rw [integral_sub (integrable_const _) hi1]; simp [condAvg]
  rw [e1]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * E)
    (ae_of_all _ fun ω' => (norm_ex_sub_le _ _).trans ?_)).trans (by simp)
  gcongr
  exact hE ω'

/-- The diameter of a cylinder. -/
lemma abs_pt_splice_sub_le (h : IsSelfSimilar μ p r t) {b : ℝ} (hb : 1 < b) {D : ℝ}
    (hD : ∀ ω : Code m, |pt r t ω| ≤ D) (ω ω' : Code m) (n : ℕ) :
    |pt r t (splice ω n ω') - pt r t ω| ≤ 2 * D * b ^ (-len (lens b r) ω n) := by
  have e1 := pt_splice h.contracting t ω ω' n
  have e2 := pt_eq (t := t) h.contracting ω n
  have e3 : pt r t (splice ω n ω') - pt r t ω
      = scale r ω n * (pt r t ω' - pt r t fun i => ω (n + i)) := by rw [e1, e2]; ring
  rw [e3, abs_mul, abs_scale hb h.ratio_ne, mul_comm]
  gcongr
  refine (abs_sub _ _).trans ?_
  linarith [hD ω', hD fun i => ω (n + i)]

/-- The phase of the exponential sum. -/
noncomputable def orbitPhase {ι : Type*} [Fintype ι] (b : ι → ℕ) (f : ι → ℝ → ℝ) (h : ι → ℤ) (n : ℕ)
    (x : ℝ) : ℝ := ∑ i, (h i : ℝ) * ((b i : ℝ) ^ n * f i x)

section

variable {ι : Type*} [Fintype ι] {b : ι → ℕ} {f : ι → ℝ → ℝ} {h : ι → ℤ}

/-- The phase is Lipschitz with a constant governed by the largest active base. -/
lemma orbitPhase_sub_le {i₀ : ι} (hb : ∀ i, h i ≠ 0 → b i ≤ b i₀) {Λ H : ℝ}
    (hΛ : ∀ i x y, |f i x - f i y| ≤ Λ * |x - y|) (hH : ∀ i, |(h i : ℝ)| ≤ H) (n : ℕ) (x y : ℝ) :
    |orbitPhase b f h n x - orbitPhase b f h n y|
      ≤ Fintype.card ι * (H * ((b i₀ : ℝ) ^ n * (Λ * |x - y|))) := by
  have e1 : orbitPhase b f h n x - orbitPhase b f h n y
      = ∑ i, (h i : ℝ) * ((b i : ℝ) ^ n * (f i x - f i y)) := by
    unfold orbitPhase
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH i₀)
  have hL0 : 0 ≤ Λ * |x - y| := (abs_nonneg _).trans (hΛ i₀ x y)
  rw [e1]
  have e2 : (Fintype.card ι : ℝ) * (H * ((b i₀ : ℝ) ^ n * (Λ * |x - y|)))
      = ∑ _i : ι, H * ((b i₀ : ℝ) ^ n * (Λ * |x - y|)) := by simp
  rw [e2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : h i = 0
  · simp only [hi, Int.cast_zero, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b i : ℝ) ^ n)]
    have := hb i hi
    gcongr
    · exact hH i
    · exact hΛ i x y

/-- The linearization of the phase. -/
lemma orbitPhase_linear {i₀ : ι} (hb : ∀ i, i ≠ i₀ → h i ≠ 0 → b i ≤ b i₀ - 1) {Λ H E₀ G : ℝ}
    (hΛ : ∀ i x y, |f i x - f i y| ≤ Λ * |x - y|) (hH : ∀ i, |(h i : ℝ)| ≤ H) (n : ℕ) {x z : ℝ}
    (hE : |f i₀ z - f i₀ x - G * (z - x)| ≤ E₀) :
    |orbitPhase b f h n z - orbitPhase b f h n x - h i₀ * (b i₀ : ℝ) ^ n * G * (z - x)|
      ≤ H * ((b i₀ : ℝ) ^ n * E₀)
        + Fintype.card ι * (H * (((b i₀ - 1 : ℕ) : ℝ) ^ n * (Λ * |z - x|))) := by
  classical
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH i₀)
  have hL0 : 0 ≤ Λ * |z - x| := (abs_nonneg _).trans (hΛ i₀ z x)
  have e1 : orbitPhase b f h n z - orbitPhase b f h n x - h i₀ * (b i₀ : ℝ) ^ n * G * (z - x)
      = h i₀ * ((b i₀ : ℝ) ^ n * (f i₀ z - f i₀ x - G * (z - x)))
        + ∑ i ∈ univ.erase i₀, (h i : ℝ) * ((b i : ℝ) ^ n * (f i z - f i x)) := by
    have e2 : orbitPhase b f h n z - orbitPhase b f h n x
        = ∑ i, (h i : ℝ) * ((b i : ℝ) ^ n * (f i z - f i x)) := by
      unfold orbitPhase
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e2, ← add_sum_erase _ _ (mem_univ i₀)]; ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b i₀ : ℝ) ^ n)]
    gcongr
    exact hH i₀
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ univ.erase i₀, H * (((b i₀ - 1 : ℕ) : ℝ) ^ n * (Λ * |z - x|)) := by
          refine sum_le_sum fun i hi => ?_
          by_cases hi0 : h i = 0
          · simp only [hi0, Int.cast_zero, zero_mul, abs_zero]; positivity
          · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b i : ℝ) ^ n)]
            have := hb i (ne_of_mem_erase hi) hi0
            gcongr
            · exact hH i
            · exact hΛ i z x
      _ ≤ ∑ _i : ι, H * (((b i₀ - 1 : ℕ) : ℝ) ^ n * (Λ * |z - x|)) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
      _ = _ := by simp

end

end EffectiveSelfSimilarNormality
