import Conjectures.NormalityBeyondPisot.Resample
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Time averages: telescoping, and the uniform phase of an irrational rotation
-/

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- Averages of a bounded sequence and of its shift have the same limits. -/
lemma tendsto_avg_shift {u : ℕ → ℝ} {C : ℝ} (hu : ∀ k, |u k| ≤ C) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u (k + 1)
      - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 2 * C * (N : ℝ)⁻¹) atTop (𝓝 (2 * C * 0)) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul _
  rw [mul_zero] at h1
  refine squeeze_zero_norm (fun N => ?_) h1
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹), mul_comm]
  gcongr
  have := abs_sub (u N) (u 0)
  linarith [hu N, hu 0]

/-- A probability on the circle that is invariant under an irrational rotation is the Haar
probability. -/
lemma isAddLeftInvariant_of_rotation {p : ℝ} [Fact (0 < p)] {s : ℝ} (hirr : Irrational (s / p))
    {m : Measure (AddCircle p)} [IsProbabilityMeasure m]
    (h : ∀ G : AddCircle p →ᵇ ℝ, ∫ z, G (z + (s : AddCircle p)) ∂m = ∫ z, G z ∂m) :
    m.IsAddLeftInvariant := by
  set H : Set (AddCircle p) := {v | ∀ G : AddCircle p →ᵇ ℝ, ∫ z, G (z + v) ∂m = ∫ z, G z ∂m} with hH
  have hclosed : IsClosed H := by
    rw [hH, ofPred_forall]
    refine isClosed_iInter fun G => isClosed_eq ?_ continuous_const
    refine continuous_of_dominated (bound := fun _ => ‖G‖)
      (fun v => (G.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (fun v => Eventually.of_forall fun z => G.norm_coe_le_norm _) (integrable_const _)
      (Eventually.of_forall fun z => G.continuous.comp (by fun_prop))
  have hadd : ∀ v ∈ H, ∀ w ∈ H, v + w ∈ H := fun v hv w hw G => by
    refine Eq.trans ?_ ((hw (G.compContinuous ⟨fun z => z + v, by fun_prop⟩)).trans (hv G))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [add_assoc, add_comm w v]
  have hneg : ∀ v ∈ H, -v ∈ H := fun v hv G => by
    refine Eq.trans ?_ ((hv (G.compContinuous ⟨fun z => z + -v, by fun_prop⟩)).symm.trans ?_)
    · rfl
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  have hs : (s : AddCircle p) ∈ H := h
  have hzero : (0 : AddCircle p) ∈ H := fun G => by simp
  have hnat : ∀ n : ℕ, n • (s : AddCircle p) ∈ H := fun n => by
    induction n with
    | zero => simpa using hzero
    | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hs
  have hint : ∀ n : ℤ, n • (s : AddCircle p) ∈ H := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hnat n
    · simpa using hneg _ (hnat n)
  have hdense := AddCircle.denseRange_zsmul_coe_iff.2 hirr
  have hall : ∀ v, v ∈ H := fun v => by
    have := hdense.closure_range
    have h2 : closure (range fun n : ℤ => n • (s : AddCircle p)) ⊆ H :=
      closure_minimal (range_subset_iff.2 hint) hclosed
    exact h2 (this ▸ mem_univ v)
  refine ⟨fun v => ?_⟩
  have hm : Measurable fun z : AddCircle p => v + z := measurable_const_add v
  have : IsProbabilityMeasure (m.map fun z => v + z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map hm.aemeasurable G.continuous.aestronglyMeasurable, ← hall v G]
  simp only [add_comm]

/-- The phase after `k` steps. -/
noncomputable def rot (l : ℝ) (k : ℕ) : ℝ := k - ⌊(k : ℝ) / l⌋₊ * l

lemma rot_mem {l : ℝ} (hl : 0 < l) (k : ℕ) : rot l k ∈ Icc (0 : ℝ) l := by
  have h1 : (⌊(k : ℝ) / l⌋₊ : ℝ) ≤ k / l := Nat.floor_le (by positivity)
  have h2 : (k : ℝ) / l < ⌊(k : ℝ) / l⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  constructor <;> rw [rot] <;> linarith

/-- **The phase of an irrational rotation is uniformly distributed**, along any filter of times. -/
theorem uniform_phase {l : ℝ} (hl : 0 < l) (hirr : Irrational l) {m : Measure ℝ}
    [IsProbabilityMeasure m] {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (h : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (rot l (k + 1))) F
      (𝓝 (∫ x, g x ∂m))) : m = unif l := by
  have hfact : Fact (0 < l) := ⟨hl⟩
  have hmk : Measurable ((↑) : ℝ → AddCircle l) := AddCircle.measurable_mk'
  have hmkc : Continuous ((↑) : ℝ → AddCircle l) := AddCircle.continuous_mk' l
  have hrot : ∀ k, ((rot l k : ℝ) : AddCircle l) = ((k : ℝ) : AddCircle l) := fun k => by
    rw [rot, AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
  -- the support
  have hsupp : m (Icc 0 l)ᶜ = 0 := by
    have hc : IsClosed (Icc (0 : ℝ) l) := isClosed_Icc
    set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
    have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
    have hlim := tendsto_integral_thickenedIndicator_of_isClosed m hc hδ0 tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : ∀ n, ∫ x, (thickenedIndicator (hδ0 n) (Icc 0 l) x : ℝ) ∂m = 1 := fun n => by
      set g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (thickenedIndicator (hδ0 n) (Icc 0 l) x : ℝ)) (by fun_prop) 1 fun x => by
          rw [Real.norm_of_nonneg NNReal.zero_le_coe]
          exact_mod_cast thickenedIndicator_le_one (hδ0 n) _ x with hg
      refine tendsto_nhds_unique (h g) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hF (eventually_gt_atTop 0)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have e : ∀ k ∈ Finset.range N, g (rot l (k + 1)) = 1 := fun k _ => by
        change (thickenedIndicator (hδ0 n) (Icc 0 l) (rot l (k + 1)) : ℝ) = 1
        rw [thickenedIndicator_one (hδ0 n) _ (rot_mem hl _)]; rfl
      rw [Finset.sum_congr rfl e]; simp [hN0]
    simp only [h1] at hlim
    have h2 := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [prob_compl_eq_zero_iff hc.measurableSet]
    rw [measureReal_def] at h2
    exact (ENNReal.toReal_eq_one_iff _).1 h2
  set m₀ := m.map ((↑) : ℝ → AddCircle l) with hm₀
  have hm₀p : IsProbabilityMeasure m₀ :=
    (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hlim₀ : ∀ G : AddCircle l →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      G (((k + 1 : ℕ) : ℝ) : AddCircle l)) F (𝓝 (∫ z, G z ∂m₀)) := fun G => by
    rw [hm₀, integral_map hmk.aemeasurable G.continuous.aestronglyMeasurable]
    have := h (G.compContinuous ⟨_, hmkc⟩)
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hrot] using this
  have hinv : m₀.IsAddLeftInvariant := by
    refine isAddLeftInvariant_of_rotation (s := 1) (by rw [one_div]; exact hirr.inv) fun G => ?_
    have h1 := hlim₀ (G.compContinuous ⟨fun z => z + ((1 : ℝ) : AddCircle l), by fun_prop⟩)
    have h2 := (hlim₀ G).add ((tendsto_avg_shift (u := fun k => G (((k + 1 : ℕ) : ℝ) : AddCircle l))
      (C := ‖G‖) fun k => G.norm_coe_le_norm _).mono_left hF)
    rw [add_zero] at h2
    refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
    rw [add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [← AddCircle.coe_add]; push_cast; rfl
  set c := (m₀.addHaarScalarFactor (volume : Measure (AddCircle l))) with hc
  have hsmul : m₀ = c • (volume : Measure (AddCircle l)) := Measure.isAddLeftInvariant_eq_smul _ _
  have hvol : (volume.restrict (Ioc 0 l)).map ((↑) : ℝ → AddCircle l) = volume := by
    have := (AddCircle.measurePreserving_mk l 0).map_eq
    rwa [zero_add] at this
  -- back to the line
  have hnull : ∀ r : ℝ, r ∈ ({0, l} : Set ℝ) → m {r} = 0 := by
    have h0 : m₀ {(0 : AddCircle l)} = 0 := by
      have h1 : (volume : Measure (AddCircle l)) {0} = 0 := by
        rw [← hvol, Measure.map_apply hmk (measurableSet_singleton _)]
        refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
        refine Set.Countable.measure_zero ((countable_range fun n : ℤ => (n : ℝ) * l).mono ?_) _
        intro v hv
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff l).1 hv
        exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩
      rw [hsmul, Measure.smul_apply, h1, smul_zero]
    intro r hr
    refine measure_mono_null (t := (↑) ⁻¹' {(0 : AddCircle l)}) ?_ ?_
    · intro v hv
      have hv : v = r := hv
      rw [hv]
      rcases hr with hr | hr
      · rw [hr]; exact QuotientAddGroup.mk_zero _
      · have hr : r = l := hr
        rw [hr]; exact AddCircle.coe_period l
    · rw [← Measure.map_apply hmk (measurableSet_singleton _)]; exact h0
  set γ : AddCircle l → ℝ := fun z => (AddCircle.equivIoc l 0 z : ℝ) with hγ
  have hγm : Measurable γ := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc l 0).measurable
  have hγr : ∀ v ∈ Ioc (0 : ℝ) l, γ v = v := fun v hv =>
    AddCircle.equivIoc_coe_of_mem (p := l) (a := 0) (by simpa using hv)
  have hback : ∀ m' : Measure ℝ, m' (Ioc 0 l)ᶜ = 0 → (m'.map ((↑) : ℝ → AddCircle l)).map γ = m' := by
    intro m' hm'
    rw [Measure.map_map hγm hmk]
    have : γ ∘ ((↑) : ℝ → AddCircle l) =ᵐ[m'] id := by
      have h1 : ∀ᵐ v ∂m', v ∈ Ioc 0 l := hm'
      filter_upwards [h1] with v hv using hγr v hv
    rw [Measure.map_congr this, Measure.map_id]
  have hm1 : m (Ioc 0 l)ᶜ = 0 := by
    refine measure_mono_null (t := (Icc 0 l)ᶜ ∪ {0}) (fun v hv => ?_)
      (measure_union_null hsupp (hnull 0 (by simp)))
    by_cases h0 : v = 0
    · exact Or.inr h0
    · refine Or.inl fun hv' => hv ⟨lt_of_le_of_ne hv'.1 (Ne.symm h0), hv'.2⟩
  have h1 : m = c • volume.restrict (Ioc 0 l) := by
    rw [← hback m hm1, ← hback (volume.restrict (Ioc 0 l)) (by
      rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]), hvol]
    change m₀.map γ = _
    rw [hsmul]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hγm hs, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hγm hs]
  have hcl : (c : ENNReal) * ENNReal.ofReal l = 1 := by
    have h2 := measure_univ (μ := m)
    rw [h1] at h2
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at h2
    exact h2
  rw [h1, unif, restrict_Ioc_eq_restrict_Icc]
  have : (c : ENNReal) = (ENNReal.ofReal l)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hcl
  rw [← this]; rfl

end NormalityBeyondPisot
