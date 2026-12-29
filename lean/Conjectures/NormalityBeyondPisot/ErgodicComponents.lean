import Conjectures.NormalityBeyondPisot.Host
import Mathlib.Probability.Kernel.Condexp

/-!
# Ergodic components

The conditional laws of an invariant probability on the line given the invariant σ-algebra are
almost surely invariant and ergodic. This is the ergodic decomposition used to extend the theorem
on sources of positive entropy.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The ergodic component of `x`: the conditional law of `μ` given the invariant σ-algebra. -/
noncomputable def component (T : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) : Measure ℝ :=
  condExpKernel μ (MeasurableSpace.invariants T) x

instance (T : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) : IsProbabilityMeasure (component T μ x) := by
  unfold component; infer_instance

section criterion

variable {T : ℝ → ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]

/-- The averages of the indicator of a half line. -/
noncomputable def rayAverage (T : ℝ → ℝ) (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  birkhoffAverage ℝ T ((Iio (q : ℝ)).indicator fun _ => (1 : ℝ)) n x

lemma ext_rays {κ κ' : Measure ℝ} [IsFiniteMeasure κ] (h : ∀ q : ℚ, κ (Iio (q : ℝ)) = κ' (Iio (q : ℝ)))
    (hu : κ univ = κ' univ) : κ = κ' := by
  refine ext_of_generate_finite _ ((Real.borel_eq_generateFrom_Iio_rat ▸ BorelSpace.measurable_eq (α := ℝ)))
    Real.isPiSystem_Iio_rat (fun s hs => ?_) hu
  obtain ⟨q, hq⟩ := mem_iUnion.1 hs
  rw [mem_singleton_iff.1 hq]; exact h q

/-- An invariant probability is ergodic if the averages of half lines have constant limits. -/
lemma ergodic_of_rays (hT : MeasurePreserving T κ κ)
    (h : ∀ q : ℚ, ∀ᵐ x ∂κ, Tendsto (fun n => rayAverage T q n x) atTop (𝓝 (κ.real (Iio (q : ℝ))))) : Ergodic T κ := by
  refine Ergodic.of_preimage_eq hT fun A hA hinv => ?_
  have hray : ∀ q : ℚ, κ (Iio (q : ℝ) ∩ A) = κ A * κ (Iio (q : ℝ)) := by
    intro q
    set g : ℝ → ℝ := (Iio (q : ℝ)).indicator fun _ => 1 with hg
    have hgm : Measurable g := measurable_const.indicator measurableSet_Iio
    have hg1 : ∀ x, |g x| ≤ 1 := fun x => by simp only [hg, indicator]; split_ifs <;> simp
    set c := κ.real (Iio (q : ℝ) ∩ A) with hc
    have hk : ∀ k : ℕ, ∫ x in A, g (T^[k] x) ∂κ = c := fun k => by
      have h1 := hT.iterate k
      have h2 : T^[k] ⁻¹' A = A := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ, preimage_comp, ih (hT.iterate k), hinv]
      have h3 : ∫ x in A, g (T^[k] x) ∂κ = ∫ x in A, g x ∂κ := by
        conv_lhs => rw [← h2]
        have h4 := (h1.restrict_preimage hA)
        have h5 := integral_map (f := g) h4.aemeasurable hgm.aestronglyMeasurable
        rw [h4.map_eq] at h5
        exact h5.symm
      rw [h3, hg, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one, hc,
        measureReal_restrict_apply measurableSet_Iio]
    have hm : ∀ k : ℕ, Measurable fun x => g (T^[k] x) := fun k => hgm.comp (hT.measurable.iterate k)
    have havg : ∀ n : ℕ, 0 < n → ∫ x in A, rayAverage T q n x ∂κ = c := fun n hn => by
      simp only [rayAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum]
      · rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      · exact fun k _ => Integrable.of_bound (hm k).aestronglyMeasurable 1 (Eventually.of_forall fun x => hg1 _)
    have hlim : Tendsto (fun n : ℕ => ∫ x in A, rayAverage T q n x ∂κ) atTop
        (𝓝 (∫ _ in A, κ.real (Iio (q : ℝ)) ∂κ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
        (fun n => Eventually.of_forall fun x => ?_) (ae_restrict_of_ae (h q))
      · have h7 : Measurable fun x => rayAverage T q n x := by
          simp only [rayAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]
          exact (Finset.measurable_sum _ fun k _ => hm k).const_mul _
        exact h7.aestronglyMeasurable
      · simp only [rayAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [norm_mul, norm_inv, Real.norm_natCast]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1
          fun k _ => hg1 (T^[k] x))) (by positivity)).trans ?_
        rw [Finset.card_range, nsmul_eq_mul, mul_one]
        exact inv_mul_le_one
    rw [setIntegral_const, smul_eq_mul] at hlim
    have h6 : c = κ.real A * κ.real (Iio (q : ℝ)) := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (havg n hn).symm
    rw [hc, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h6
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h6
  have hext : κ.restrict A = κ A • κ := by
    refine ext_rays (fun q => ?_) ?_
    · rw [Measure.restrict_apply measurableSet_Iio, hray, Measure.smul_apply, smul_eq_mul]
    · rw [Measure.restrict_apply_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hsq := congrArg (fun m : Measure ℝ => m Aᶜ) hext
  simp only [Measure.smul_apply, smul_eq_mul] at hsq
  rw [Measure.restrict_apply hA.compl, compl_inter_self, measure_empty] at hsq
  refine eventuallyConst_pred.2 ?_
  rcases mul_eq_zero.1 hsq.symm with h0 | h0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact Or.inl ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => not_not.1 hx)

end criterion

variable {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Almost sure properties hold almost surely on almost every component. -/
lemma ae_component {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂(component T μ x), P y := by
  have hm := MeasurableSpace.invariants_le T
  have h1 : ∀ᵐ x ∂(condExpKernel μ (MeasurableSpace.invariants T) ∘ₘ μ.trim hm), P x := by
    rwa [condExpKernel_comp_trim hm]
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h1)

/-- An invariant function is constant on almost every component. -/
lemma ae_component_const {φ : ℝ → ℝ} (hφ : Measurable[MeasurableSpace.invariants T] φ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(component T μ x), φ y = φ x := by
  have hm := MeasurableSpace.invariants_le T
  have h1 : ∀ s : ℚ, ∀ᵐ x ∂μ, ∀ᵐ y ∂(component T μ x), (φ y < s ↔ φ x < s) := by
    intro s
    have hB : MeasurableSet[MeasurableSpace.invariants T] {x | φ x < s} := hφ measurableSet_Iio
    have h2 := condExpKernel_ae_eq_condExp (μ := μ) hm (hm _ hB)
    have h3 : μ⟦{x | φ x < s} | MeasurableSpace.invariants T⟧ = {x | φ x < s}.indicator fun _ => (1 : ℝ) :=
      condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hB)
        ((integrable_const (1 : ℝ)).indicator (hm _ hB))
    rw [h3] at h2
    filter_upwards [h2] with x hx
    have hx' : (component T μ x).real {x | φ x < s} = {x | φ x < s}.indicator (fun _ => (1 : ℝ)) x := hx
    by_cases hxs : φ x < s
    · rw [indicator_of_mem (show x ∈ {x | φ x < s} from hxs), measureReal_def, ENNReal.toReal_eq_one_iff] at hx'
      filter_upwards [(mem_ae_iff_prob_eq_one (hm _ hB)).2 hx'] with y hy
      exact ⟨fun _ => hxs, fun _ => hy⟩
    · rw [indicator_of_notMem (show x ∉ {x | φ x < s} from hxs), measureReal_eq_zero_iff (measure_ne_top _ _)] at hx'
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx'] with y hy
      exact ⟨fun h => absurd h hy, fun h => absurd h hxs⟩
  filter_upwards [ae_all_iff.2 h1] with x hx
  filter_upwards [ae_all_iff.2 hx] with y hy
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · obtain ⟨s, h2, h3⟩ := exists_rat_btwn hlt
    exact absurd ((hy s).2 h2) (not_lt.2 h3.le)
  · obtain ⟨s, h2, h3⟩ := exists_rat_btwn hlt
    exact absurd ((hy s).1 h2) (not_lt.2 h3.le)

/-- **Almost every component is invariant and ergodic.** -/
theorem ae_ergodic_component (hT : MeasurePreserving T μ μ) : ∀ᵐ x ∂μ, Ergodic T (component T μ x) := by
  have hm := MeasurableSpace.invariants_le T
  set g : ℚ → ℝ → ℝ := fun q => (Iio (q : ℝ)).indicator fun _ => 1 with hg
  have hgi : ∀ q, Integrable (g q) μ := fun q => (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hφ : ∀ q : ℚ, Measurable[MeasurableSpace.invariants T] fun x => (component T μ x).real (Iio (q : ℝ)) := fun q =>
    (measurable_condExpKernel measurableSet_Iio).ennreal_toReal
  have hE : ∀ᵐ x ∂μ, ∀ q : ℚ, (component T μ x).real (Iio (q : ℝ)) = (μ[g q | MeasurableSpace.invariants T]) x :=
    ae_all_iff.2 fun q => condExpKernel_ae_eq_condExp hm measurableSet_Iio
  have hB : ∀ᵐ x ∂μ, ∀ q : ℚ, Tendsto (fun n => rayAverage T q n x) atTop
      (𝓝 ((component T μ x).real (Iio (q : ℝ)))) := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hgi q), hE] with x h1 h2
    rw [h2]; exact h1
  -- invariance
  have hI : ∀ᵐ x ∂μ, ∀ q : ℚ, (component T μ x).real (T ⁻¹' Iio (q : ℝ)) = (component T μ x).real (Iio (q : ℝ)) := by
    refine ae_all_iff.2 fun q => ?_
    have hT' : MeasurableSet (T ⁻¹' Iio (q : ℝ)) := hT.measurable measurableSet_Iio
    have h1 : ∀ᵐ x ∂μ, (component T μ x).real (T ⁻¹' Iio (q : ℝ)) = (μ[g q ∘ T | MeasurableSpace.invariants T]) x :=
      condExpKernel_ae_eq_condExp hm hT'
    have h2 := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hT.integrable_comp_of_integrable (hgi q))
    have h3 := hT.quasiMeasurePreserving.ae (AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hgi q))
    filter_upwards [h1, h2, h3, hE] with x h4 h5 h6 h7
    rw [h4, h7]
    have h8 : (μ[g q | MeasurableSpace.invariants T]) (T x) = (μ[g q | MeasurableSpace.invariants T]) x :=
      congrFun (AhlbergHoffman.condExp_invariants_comp (μ := μ) (g q)) x
    rw [h8] at h6
    refine tendsto_nhds_unique h5 (h6.congr fun n => ?_)
    simp only [birkhoffAverage, birkhoffSum, Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hC : ∀ᵐ x ∂μ, ∀ q : ℚ, ∀ᵐ y ∂(component T μ x),
      (component T μ y).real (Iio (q : ℝ)) = (component T μ x).real (Iio (q : ℝ)) :=
    ae_all_iff.2 fun q => ae_component_const (hφ q)
  filter_upwards [hI, hC, ae_component (T := T) hB] with x h1 h2 h3
  have hinv : MeasurePreserving T (component T μ x) (component T μ x) := by
    refine ⟨hT.measurable, ?_⟩
    have : IsFiniteMeasure ((component T μ x).map T) := inferInstance
    refine ext_rays (fun q => ?_) ?_
    · rw [Measure.map_apply hT.measurable measurableSet_Iio]
      exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h1 q)
    · rw [Measure.map_apply hT.measurable MeasurableSet.univ, preimage_univ]
  refine ergodic_of_rays hinv fun q => ?_
  filter_upwards [h2 q, h3] with y h4 h5
  rw [← h4]; exact h5 q

/-- The components form a kernel, and `μ` is their mixture. -/
lemma exists_component_kernel (T : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ (∀ x, κ x = component T μ x) ∧ κ ∘ₘ μ = μ := by
  have hm := MeasurableSpace.invariants_le T
  let κ : Kernel ℝ ℝ := Kernel.comap (condExpKernel μ (MeasurableSpace.invariants T)) id (measurable_id'' hm)
  have hκ : ∀ x, κ x = component T μ x := fun _ => rfl
  refine ⟨κ, ⟨fun x => by rw [hκ]; infer_instance⟩, hκ, Measure.ext fun A hA => ?_⟩
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  conv_rhs => rw [← condExpKernel_comp_trim (μ := μ) hm, Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact (lintegral_trim hm (measurable_condExpKernel hA)).symm

section host

variable {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hirr : Irrational (Real.logb b a))
  (h01 : μ (Ico (0 : ℝ) 1)ᶜ = 0) (hinv : MeasurePreserving (greedy a) μ μ)
  (hent : ∀ᵐ x ∂μ, 0 < ksEntropy (greedy a) (component (greedy a) μ x))
include ha hb hirr h01 hinv hent

/-- **Invariant sources with ergodic components of positive entropy.** Let `a, b > 1` with
`log a / log b` irrational and let `μ` be a probability on `[0, 1)` that is invariant under `T_a`.
If almost every ergodic component of `μ` has positive entropy, then the orbits under `T_b` are
distributed as the Rényi–Parry probability. -/
theorem host_equidistribution_of_components {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_component_kernel (greedy a) μ
  refine host_equidistribution_mixture ha hb hirr h3 ?_ hf hf'
  filter_upwards [ae_ergodic_component hinv, hent, ae_component (T := greedy a) (P := fun x => x ∈ Ico (0 : ℝ) 1) h01]
    with x h4 h5 h6
  rw [h2]
  exact ⟨h6, h4, h5⟩

/-- If such a source is also invariant under `T_b` then it is the common Rényi–Parry probability. -/
theorem joint_invariant_of_components (hinvb : MeasurePreserving (greedy b) μ μ) :
    μ = parry b ∧ μ = parry a := by
  obtain ⟨κ, h1, h2, h3⟩ := exists_component_kernel (greedy a) μ
  refine joint_invariant_eq_parry ha hb hirr h3 ?_ hinv hinvb
  filter_upwards [ae_ergodic_component hinv, hent, ae_component (T := greedy a) (P := fun x => x ∈ Ico (0 : ℝ) 1) h01]
    with x h4 h5 h6
  rw [h2]
  exact ⟨h6, h4, h5⟩

end host

end NormalityBeyondPisot
