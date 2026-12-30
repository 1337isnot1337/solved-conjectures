import Conjectures.FinelyOpenFinitePaths.Approx
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Limits of laws of paths

A sequence of probability measures on the space of paths with their speeds, with starting points in
a bounded set and tight speeds, has a limit point.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal unitInterval

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The Lipschitz paths that start in a given ball form a compact set (Arzelà–Ascoli). -/
lemma isCompact_paths (x : Eu n) (r : ℝ) (L : ℝ≥0) :
    IsCompact {γ : C(I, Eu n) | γ 0 ∈ closedBall x r ∧ LipschitzWith L γ} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have h1 : ContinuousMap.toFun '' {γ : C(I, Eu n) | γ 0 ∈ closedBall x r ∧ LipschitzWith L γ} =
        {f : I → Eu n | f 0 ∈ closedBall x r} ∩
          ⋂ (p : I) (q : I), {f : I → Eu n | dist (f p) (f q) ≤ L * dist p q} := by
      ext f
      simp only [mem_image, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨γ, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, fun p q => h2.dist_le_mul p q⟩
      · rintro ⟨h1, h2⟩
        have h3 : LipschitzWith L f := LipschitzWith.of_dist_le_mul h2
        exact ⟨⟨f, h3.continuous⟩, ⟨h1, h3⟩, rfl⟩
    rw [h1]
    refine (isCompact_univ_pi fun _ : I => isCompact_closedBall x (r + L)).of_isClosed_subset
      ((isClosed_closedBall.preimage (continuous_apply 0)).inter (isClosed_iInter fun p =>
        isClosed_iInter fun q => isClosed_le ((continuous_apply p).dist (continuous_apply q))
          continuous_const)) ?_
    rintro f ⟨h1, h2⟩ p -
    have h3 := mem_iInter.1 (mem_iInter.1 h2 p) 0
    have h4 : dist p 0 ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
        abs_of_nonneg p.2.1]
      exact p.2.2
    have h5 : dist (f p) (f 0) ≤ L * dist p 0 := h3
    have h6 : dist (f 0) x ≤ r := h1
    rw [mem_closedBall]
    nlinarith [dist_triangle (f p) (f 0) x, L.coe_nonneg]
  · refine LipschitzWith.uniformEquicontinuous _ L (fun γ => ?_) |>.equicontinuous
    exact γ.2.2

/-- The compact sets used for tightness. -/
lemma isCompact_paths_speed (x : Eu n) (r L : ℝ) :
    IsCompact {q : C(I, Eu n) × ℝ | q.1 0 ∈ closedBall x r ∧ LipschitzWith q.2.toNNReal q.1 ∧
      0 ≤ q.2 ∧ q.2 ≤ L} := by
  refine ((isCompact_paths x r L.toNNReal).prod (isCompact_Icc (a := (0 : ℝ)) (b := L))).of_isClosed_subset
    ((isClosed_closedBall.preimage (continuous_eval_fst 0)).inter (isClosed_lipschitz.inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))) ?_
  rintro q ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, h2.weaken (Real.toNNReal_le_toNNReal h4)⟩, h3, h4⟩

/-- A limit point of a sequence of laws of paths. -/
theorem exists_cluster (Q : ℕ → ProbabilityMeasure (C(I, Eu n) × ℝ)) (x : Eu n) (r : ℝ) {T : ℝ≥0∞}
    (hT : T ≠ ∞) (h1 : ∀ᶠ k in atTop, ∀ᵐ q ∂(Q k : Measure (C(I, Eu n) × ℝ)),
      q.1 0 ∈ closedBall x r ∧ LipschitzWith q.2.toNNReal q.1 ∧ 0 ≤ q.2)
    (h2 : ∀ᶠ k in atTop, ∀ L : ℝ, 0 < L →
      (Q k : Measure (C(I, Eu n) × ℝ)) {q | L < q.2} ≤ T / ENNReal.ofReal L) :
    ∃ (P : ProbabilityMeasure (C(I, Eu n) × ℝ)) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      Tendsto Q l (𝓝 P) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.and h2)
  set A := Q '' Ici k₀ with hA
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure (C(I, Eu n) × ℝ)) :
      Measure (C(I, Eu n) × ℝ)) | μ ∈ A} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ T / ENNReal.ofReal L ≤ ε := by
      have h3 : Tendsto (fun L : ℝ => T / ENNReal.ofReal L) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_div (a := T) (ENNReal.tendsto_ofReal_atTop) (Or.inr hT)
        simpa using this
      obtain ⟨L, h4, h5⟩ := ((h3.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
      exact ⟨L, h5, h4.le⟩
    refine ⟨_, isCompact_paths_speed x r L, ?_⟩
    rintro _ ⟨μ, ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨h3, h4⟩ := hk₀ k hk
    refine le_trans (measure_mono_ae ?_) ((h4 L hL0).trans hL)
    filter_upwards [h3] with q hq hq'
    by_contra h5
    exact hq' ⟨hq.1, hq.2.1, hq.2.2, not_lt.1 h5⟩
  have hc := isCompact_closure_of_isTightMeasureSet ht
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨P, -, hP⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map Q) (by
    rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
    filter_upwards [hle (eventually_ge_atTop k₀)] with k hk
    exact subset_closure (mem_image_of_mem Q hk))
  exact ⟨P, hyperfilter ℕ, inferInstance, hle, hP⟩

section limit
variable {Q : ℕ → ProbabilityMeasure (C(I, Eu n) × ℝ)} {P : ProbabilityMeasure (C(I, Eu n) × ℝ)}
  {l : Filter ℕ} [l.NeBot]

/-- Upper bounds for the measure of an open set pass to the limit. -/
lemma measure_open_le (hl : l ≤ atTop) (hP : Tendsto Q l (𝓝 P)) {O : Set (C(I, Eu n) × ℝ)}
    (hO : IsOpen O) {b : ℝ≥0∞} (h : ∀ᶠ k in atTop, (Q k : Measure (C(I, Eu n) × ℝ)) O ≤ b) :
    (P : Measure (C(I, Eu n) × ℝ)) O ≤ b :=
  (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hO).trans
    (liminf_le_of_frequently_le' (Eventually.filter_mono hl h).frequently)

/-- Upper bounds for the mean speed pass to the limit. -/
lemma mean_speed_le (hl : l ≤ atTop) (hP : Tendsto Q l (𝓝 P)) {b : ℝ≥0∞}
    (h : ∀ᶠ k in atTop, ∫⁻ q, ENNReal.ofReal q.2 ∂(Q k : Measure (C(I, Eu n) × ℝ)) ≤ b) :
    ∫⁻ q, ENNReal.ofReal q.2 ∂(P : Measure (C(I, Eu n) × ℝ)) ≤ b := by
  let f : ℕ → BoundedContinuousFunction (C(I, Eu n) × ℝ) ℝ≥0 := fun M =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun q => min q.2.toNNReal M, (continuous_real_toNNReal.comp continuous_snd).min
        continuous_const⟩ M fun a b => by
        rw [NNReal.dist_eq, abs_le]
        have h1 : ((min a.2.toNNReal M : ℝ≥0) : ℝ) ≤ M := by exact_mod_cast min_le_right _ _
        have h2 : ((min b.2.toNNReal M : ℝ≥0) : ℝ) ≤ M := by exact_mod_cast min_le_right _ _
        have h3 := (min a.2.toNNReal (M : ℝ≥0)).coe_nonneg
        have h4 := (min b.2.toNNReal (M : ℝ≥0)).coe_nonneg
        constructor
        · change -(M : ℝ) ≤ ((min a.2.toNNReal M : ℝ≥0) : ℝ) - ((min b.2.toNNReal M : ℝ≥0) : ℝ)
          linarith
        · change ((min a.2.toNNReal M : ℝ≥0) : ℝ) - ((min b.2.toNNReal M : ℝ≥0) : ℝ) ≤ (M : ℝ)
          linarith
  have hf : ∀ M q, (f M q : ℝ≥0) = min q.2.toNNReal M := fun _ _ => rfl
  have h1 : ∀ M, ∫⁻ q, f M q ∂(P : Measure (C(I, Eu n) × ℝ)) ≤ b := fun M => by
    refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hP (f M)) ?_
    filter_upwards [hl h] with k hk
    refine (lintegral_mono fun q => ?_).trans hk
    exact ENNReal.coe_le_coe.2 (min_le_left _ _)
  have h2 : ∀ q : C(I, Eu n) × ℝ, ENNReal.ofReal q.2 = ⨆ M, (f M q : ℝ≥0∞) := by
    intro q
    refine le_antisymm ?_ (iSup_le fun M => ENNReal.coe_le_coe.2 (min_le_left _ _))
    obtain ⟨M, hM⟩ := exists_nat_ge q.2.toNNReal
    refine le_iSup_of_le M (ENNReal.coe_le_coe.2 ?_)
    rw [hf, min_eq_left hM]
  simp_rw [h2]
  have h3 : ∀ M, Measurable fun q => (f M q : ℝ≥0∞) := fun M =>
    (ENNReal.continuous_coe.comp (f M).continuous).measurable
  rw [lintegral_iSup h3
    fun M M' hM q => ENNReal.coe_le_coe.2 (min_le_min_left _ (by exact_mod_cast hM))]
  exact iSup_le h1

end limit

/-- The integral of a lower semicontinuous function along the path is lower semicontinuous. -/
lemma lowerSemicontinuous_integral (a : ℝ) {ρ : Eu n → ℝ≥0∞} (hρ : LowerSemicontinuous ρ) :
    LowerSemicontinuous fun q : C(I, Eu n) × ℝ => ∫⁻ p in Icc a 1, ρ (ext q.1 p) := by
  refine lowerSemicontinuous_iff_le_liminf.2 fun q => ?_
  have hm : ∀ q : C(I, Eu n) × ℝ, Measurable fun p => ρ (ext q.1 p) := fun q =>
    hρ.measurable.comp (continuous_ext.comp (continuous_const.prodMk continuous_id)).measurable
  refine le_trans (lintegral_mono fun p => ?_) (lintegral_liminf_le fun q => hm q)
  have h1 : LowerSemicontinuous fun q : C(I, Eu n) × ℝ => ρ (ext q.1 p) :=
    hρ.comp (continuous_ext.comp (continuous_fst.prodMk continuous_const))
  exact lowerSemicontinuous_iff_le_liminf.1 h1 q

end FinelyOpenFinitePaths
