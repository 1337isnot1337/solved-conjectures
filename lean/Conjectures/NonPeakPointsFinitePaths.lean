import Conjectures.NonPeakPointsFinitePaths.Field
import Conjectures.NonPeakPointsFinitePaths.Transport
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Paths of finite length that end at a non-peak point

Let `K` be a compact subset of the plane and `R K` the algebra of all uniform limits on `K` of
rational functions with poles outside `K`.

* `random_path`: Theorem 1.  If a probability measure `μ` on `K` represents `x₀`, there is a random
  path in `K` that starts at `x₀`, whose end has the law `μ`, and whose mean length is at most
  `2 √(area K / π)`.
* `ae_exists_path`: `μ`-almost every point of `K` is joined to `x₀` by a path of finite length in
  `K`.
* `exists_simple_arc`: such a path contains a simple arc with the same ends.
* `exists_arc_of_not_isPeakPoint`: the answer to the question of Øksendal (Problem 7.47 of Hayman
  and Lingham).  Every point that is not a peak point is the end of a simple arc of finite length.
* `gleason_path`: Theorem 2 on the Gleason parts of `R K`.
* `random_path_of_field`: Proposition 3, on general vector fields.

The integral over the paths is meaningful because `measurable_lengthIn` shows that the length in a
Borel set is a Borel function of the path.

Paths are Lipschitz maps on `[0,1]`, and `lengthIn γ A` is the integral of `|γ'|` over the set of
all `s` with `γ(s) ∈ A`.
-/

open MeasureTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal Real

namespace NonPeakPointsFinitePaths

/-- The path `γ`, extended to the real line by constants. -/
noncomputable def ext (γ : C(I, ℂ)) : ℝ → ℂ := IccExtend zero_le_one γ

/-- The length `∫₀¹ 1_A(γ(s)) |γ'(s)| ds` of the path `γ` in the set `A`. -/
noncomputable def lengthIn (γ : C(I, ℂ)) (A : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 1, (ext γ ⁻¹' A).indicator (fun s => ‖deriv (ext γ) s‖ₑ) s

/-- `γ` is a path in `K`, that is, a Lipschitz map on `[0,1]` with values in `K`. -/
def IsPathIn (K : Set ℂ) (γ : C(I, ℂ)) : Prop := (∃ L : ℝ≥0, LipschitzWith L γ) ∧ ∀ t, γ t ∈ K

section length

variable {γ : C(I, ℂ)}

lemma ext_coe (γ : C(I, ℂ)) (t : I) : ext γ t = γ t := IccExtend_val _ _ _

lemma lipschitzWith_ext {L : ℝ≥0} (h : LipschitzWith L γ) : LipschitzWith L (ext γ) := by
  have := h.comp (LipschitzWith.projIcc (zero_le_one (α := ℝ)))
  rwa [mul_one] at this

/-- The length in `A` is at most the Lipschitz constant times the time in `A`. -/
lemma lengthIn_le {L : ℝ≥0} (h : LipschitzWith L γ) (A : Set ℂ) :
    lengthIn γ A ≤ L * volume {t : I | γ t ∈ A} := by
  have h1 : volume {t : I | γ t ∈ A} = volume.restrict (Icc (0 : ℝ) 1) (ext γ ⁻¹' A) := by
    rw [← unitInterval.measurePreserving_coe.map_eq,
      unitInterval.measurableEmbedding_coe.map_apply]
    congr 1
    ext t
    simp [ext_coe]
  rw [h1]
  refine (lintegral_mono fun s => ?_).trans (lintegral_indicator_const_le (ext γ ⁻¹' A) (L : ℝ≥0∞))
  refine indicator_le_indicator ?_
  exact enorm_le_coe.2 (norm_deriv_le_of_lipschitz (lipschitzWith_ext h))

/-- The length of a path is finite. -/
lemma lengthIn_lt_top {K : Set ℂ} (h : IsPathIn K γ) (A : Set ℂ) : lengthIn γ A < ⊤ := by
  obtain ⟨L, hL⟩ := h.1
  exact (lengthIn_le hL A).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))

/-- The length in a Borel set is a Borel function of the path. -/
lemma measurable_lengthIn {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable fun γ : C(I, ℂ) => lengthIn γ A := by
  have hc : Continuous (Function.uncurry fun (γ : C(I, ℂ)) (s : ℝ) => ext γ s) := by
    change Continuous fun q : C(I, ℂ) × ℝ => q.1 (projIcc 0 1 zero_le_one q.2)
    have h1 : Continuous fun q : C(I, ℂ) × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.2 :=
      continuous_projIcc.comp continuous_snd
    fun_prop
  have hd := measurable_deriv_with_param hc
  have h1 : Measurable fun q : C(I, ℂ) × ℝ =>
      (Function.uncurry (fun (γ : C(I, ℂ)) (s : ℝ) => ext γ s) ⁻¹' A).indicator
        (fun q => ‖deriv (ext q.1) q.2‖ₑ) q := hd.enorm.indicator (hc.measurable hA)
  exact h1.lintegral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) 1))

end length

/-- A path that is in the closed set `F` at almost all times is in `F` at all times. -/
lemma forall_mem_of_ae_mem {γ : C(I, ℂ)} {F : Set ℂ} (hF : IsClosed F)
    (h : ∀ᵐ t : I, γ t ∈ F) (t : I) : γ t ∈ F := by
  by_contra ht
  have hU : {t : I | γ t ∉ F} ∈ 𝓝 t := (hF.isOpen_compl.preimage γ.continuous).mem_nhds ht
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with h1 | h1
  · obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, by rw [h1]; exact zero_lt_one⟩
    have h2 := measure_mono_null hsub h
    rw [unitInterval.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    exact absurd (Subtype.coe_lt_coe.2 ha) (by linarith)
  · obtain ⟨a, ha, hsub⟩ := exists_Ico_subset_of_mem_nhds hU ⟨1, h1⟩
    have h2 := measure_mono_null hsub h
    rw [unitInterval.volume_Ico, ENNReal.ofReal_eq_zero] at h2
    exact absurd (Subtype.coe_lt_coe.2 ha) (by linarith)

/-- The remark on the set of ends: a property of the end that holds almost surely holds almost
everywhere for the law of the end. -/
lemma ae_map_of_ae {P : Measure TimedPath} [IsProbabilityMeasure P] {e : TimedPath → ℂ}
    (he : Continuous e) {Q : ℂ → Prop} (h : ∀ᵐ p ∂P, Q (e p)) : ∀ᵐ y ∂P.map e, Q y := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨C, hCN, hC, hlt⟩ := hNm.compl.exists_isCompact_lt_add (measure_ne_top P _)
    (ENNReal.coe_pos.2 hε).ne'
  have hCm := (hC.image he).measurableSet
  calc P.map e {y | ¬ Q y} ≤ P.map e (e '' C)ᶜ := by
        refine measure_mono fun y hy => ?_
        rintro ⟨p, hp, rfl⟩
        exact hCN hp (hN hy)
    _ = P (e ⁻¹' (e '' C)ᶜ) := Measure.map_apply he.measurable hCm.compl
    _ ≤ P Cᶜ := measure_mono fun p hp hpC => hp (mem_image_of_mem e hpC)
    _ ≤ 0 + ε := by
        rw [prob_compl_eq_one_sub hNm, hN0, tsub_zero] at hlt
        rw [prob_compl_eq_one_sub hC.measurableSet, zero_add, tsub_le_iff_left]
        exact hlt.le

/-! ### Paths from plans -/

section plans

variable {x₀ : ℂ} {P : Measure TimedPath} {X : ℂ → ℂ}

/-- If the field vanishes on `A`, then almost surely the path is constant or spends no time
in `A`. -/
lemma ae_const_or_ae_notMem [IsProbabilityMeasure P] (hg : ∀ᵐ p ∂P, p ∈ goodPaths x₀)
    (hb : ∀ A : Set ℂ, MeasurableSet A →
      ∫⁻ p, ENNReal.ofReal p.1 * volume {t : I | p.2 t ∈ A} ∂P ≤ ∫⁻ z in A, ‖X z‖ₑ)
    {A : Set ℂ} (hA : MeasurableSet A) (h0 : ∀ z ∈ A, X z = 0) :
    ∀ᵐ p ∂P, (∀ t, p.2 t = x₀) ∨ ∀ᵐ t : I, p.2 t ∉ A := by
  have h1 : ∫⁻ z in A, ‖X z‖ₑ = 0 := by
    rw [setLIntegral_congr_fun hA (g := fun _ => 0) fun z hz => by simp [h0 z hz], lintegral_zero]
  have h2 := le_antisymm ((hb A hA).trans h1.le) zero_le
  have he : Continuous fun q : TimedPath × I => q.1.2 q.2 := by fun_prop
  have hm : Measurable fun p : TimedPath => ENNReal.ofReal p.1 * volume {t : I | p.2 t ∈ A} :=
    (by fun_prop : Measurable fun p : TimedPath => ENNReal.ofReal p.1).mul
      (measurable_measure_prodMk_left (he.measurable hA))
  rw [lintegral_eq_zero_iff hm] at h2
  filter_upwards [h2, hg] with p hp hpg
  rcases mul_eq_zero.1 hp with h3 | h3
  · left
    intro t
    have h4 := hpg.2.1.dist_le_mul t 0
    rw [Real.toNNReal_eq_zero.2 (ENNReal.ofReal_eq_zero.1 h3), NNReal.coe_zero, zero_mul,
      hpg.2.2] at h4
    exact dist_le_zero.1 h4
  · right
    rw [ae_iff]
    simpa using h3

/-- The paths of a plan stay in `K`. -/
lemma ae_mem_of_plan {K : Set ℂ} (hK : IsClosed K) (hx₀ : x₀ ∈ K) [IsProbabilityMeasure P]
    (hg : ∀ᵐ p ∂P, p ∈ goodPaths x₀)
    (hb : ∀ A : Set ℂ, MeasurableSet A →
      ∫⁻ p, ENNReal.ofReal p.1 * volume {t : I | p.2 t ∈ A} ∂P ≤ ∫⁻ z in A, ‖X z‖ₑ)
    (h0 : ∀ z ∉ K, X z = 0) : ∀ᵐ p ∂P, ∀ t, p.2 t ∈ K := by
  filter_upwards [ae_const_or_ae_notMem hg hb hK.measurableSet.compl h0] with p hp
  rcases hp with h | h
  · intro t; rw [h t]; exact hx₀
  · exact forall_mem_of_ae_mem hK (h.mono fun t ht => not_not.1 ht)

end plans

/-- **Proposition 3.** Let `K` be compact, `x₀ ∈ K`, let `μ` be a probability measure on `K`, and
let `X` be an integrable vector field that vanishes outside `K` and satisfies `div X = δ - μ`.
There is a random path `γ` in `K` that starts at `x₀` and whose end has the law `μ`, such that for
every Borel set `A` the mean length of `γ` in `A` is at most `∫_A |X| dA`. -/
theorem random_path_of_field {K : Set ℂ} (hK : IsCompact K) {x₀ : ℂ} (hx₀ : x₀ ∈ K)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) {X : ℂ → ℂ}
    (hX : IsTransportField K x₀ μ X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (γ : Ω → C(I, ℂ)),
      IsProbabilityMeasure P ∧ Measurable γ ∧ (∀ ω, IsPathIn K (γ ω) ∧ γ ω 0 = x₀) ∧
      P.map (fun ω => γ ω 1) = μ ∧
      ∀ A : Set ℂ, MeasurableSet A → ∫⁻ ω, lengthIn (γ ω) A ∂P ≤ ∫⁻ z in A, ‖X z‖ₑ := by
  classical
  obtain ⟨P, hP, hg, hlaw, hb⟩ := exists_plan hK hx₀ hμ hX
  let G : Set TimedPath := goodPaths x₀ ∩ {p | ∀ t, p.2 t ∈ K}
  have hGc : IsClosed G := by
    refine (isClosed_goodPaths x₀).inter ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun t => hK.isClosed.preimage
      ((ContinuousEvalConst.continuous_eval_const t).comp continuous_snd)
  have hG : ∀ᵐ p ∂P, p ∈ G := by
    filter_upwards [hg, ae_mem_of_plan hK.isClosed hx₀ hg hb hX.eq_zero] with p h1 h2
    exact ⟨h1, h2⟩
  let γ : TimedPath → C(I, ℂ) := G.piecewise (fun p => p.2) fun _ => ContinuousMap.const I x₀
  have hγ : ∀ p ∈ G, γ p = p.2 := fun p hp => piecewise_eq_of_mem _ _ _ hp
  refine ⟨TimedPath, inferInstance, P, γ, hP, ?_, fun p => ?_, ?_, fun A hA => ?_⟩
  · exact Measurable.piecewise hGc.measurableSet measurable_snd measurable_const
  · by_cases hp : p ∈ G
    · rw [hγ p hp]
      exact ⟨⟨⟨_, hp.1.2.1⟩, hp.2⟩, hp.1.2.2⟩
    · have : γ p = ContinuousMap.const I x₀ := piecewise_eq_of_notMem _ _ _ hp
      rw [this]
      exact ⟨⟨⟨0, LipschitzWith.const _⟩, fun _ => hx₀⟩, rfl⟩
  · rw [← hlaw]
    exact Measure.map_congr (hG.mono fun p hp => by simp only [hγ p hp])
  · refine le_trans (lintegral_mono_ae ?_) (hb A hA)
    filter_upwards [hG] with p hp
    rw [hγ p hp]
    exact lengthIn_le hp.1.2.1 A

/-! ### Theorem 1 -/

section represents

variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {x₀ : K}

/-- The field of Section 1 satisfies the assumptions of Proposition 3. -/
lemma isTransportField_field (h : Represents μ x₀) :
    IsTransportField K x₀ (μ.map Subtype.val) (field μ x₀) where
  integrable := ⟨(measurable_field μ x₀).aestronglyMeasurable,
    (lintegral_field_le h).trans_lt ENNReal.ofReal_lt_top⟩
  eq_zero z hz := by rw [field, cauchyDiff_eq_zero_of_notMem h hz]; simp
  div_eq φ h1 h2 := by
    rw [integral_fderiv_field μ x₀ (h1.of_le (by exact_mod_cast le_top)) h2,
      integral_map measurable_subtype_coe.aemeasurable h1.continuous.aestronglyMeasurable]

omit [CompactSpace K] [IsProbabilityMeasure μ] in
lemma map_val_compl (hK : IsCompact K) : (μ.map Subtype.val : Measure ℂ) Kᶜ = 0 := by
  rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
  convert measure_empty (μ := μ)
  ext z; simp

omit [CompactSpace K] in
lemma isProbabilityMeasure_map_val : IsProbabilityMeasure (μ.map Subtype.val : Measure ℂ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance

/-- **Theorem 1.** Let `K` be compact and let the probability measure `μ` on `K` represent `x₀`.
There is a random path `γ` with values in `K` and `γ(0) = x₀`, whose end `γ(1)` has the law `μ`,
such that the mean length of `γ` is at most `2 √(area K / π)`.  The assumption `μ({x₀}) = 0` of the
paper is not needed here. -/
theorem random_path (h : Represents μ x₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (γ : Ω → C(I, ℂ)),
      IsProbabilityMeasure P ∧ Measurable γ ∧ (∀ ω, IsPathIn K (γ ω) ∧ γ ω 0 = x₀) ∧
      P.map (fun ω => γ ω 1) = μ.map Subtype.val ∧
      ∫⁻ ω, lengthIn (γ ω) univ ∂P ≤ ENNReal.ofReal (2 * √(volume.real K / π)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have := isProbabilityMeasure_map_val (μ := μ)
  obtain ⟨Ω, m, P, γ, h1, h2, h3, h4, h5⟩ :=
    random_path_of_field hK x₀.2 (map_val_compl hK) (isTransportField_field h)
  refine ⟨Ω, m, P, γ, h1, h2, h3, h4, (h5 univ MeasurableSet.univ).trans ?_⟩
  rw [setLIntegral_univ]
  exact lintegral_field_le h

/-- `μ`-almost every point is joined to `x₀` by a path in `K` that is at almost all times at points
where `h` does not vanish, or that is constant. -/
lemma ae_exists_path_aux (h : Represents μ x₀) :
    ∀ᵐ y : K ∂μ, ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = x₀ ∧ γ 1 = y ∧
      ((∀ t, γ t = x₀) ∨ ∀ᵐ t : I, cauchyDiff μ x₀ (γ t) ≠ 0) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have := isProbabilityMeasure_map_val (μ := μ)
  have hX := isTransportField_field h
  obtain ⟨P, hP, hg, hlaw, hb⟩ := exists_plan hK x₀.2 (map_val_compl hK) hX
  have hA : MeasurableSet {z | cauchyDiff μ x₀ z = 0} :=
    measurable_cauchyDiff μ x₀ (measurableSet_singleton 0)
  have h1 := ae_const_or_ae_notMem hg hb hA fun z hz => by
    rw [field, (hz : cauchyDiff μ x₀ z = 0)]; simp
  have h2 : ∀ᵐ p ∂P, ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = x₀ ∧ γ 1 = p.2 1 ∧
      ((∀ t, γ t = x₀) ∨ ∀ᵐ t : I, cauchyDiff μ x₀ (γ t) ≠ 0) := by
    filter_upwards [hg, h1, ae_mem_of_plan hK.isClosed x₀.2 hg hb hX.eq_zero] with p h3 h4 h5
    exact ⟨p.2, ⟨⟨_, h3.2.1⟩, h5⟩, h3.2.2, rfl, h4⟩
  have h3 := ae_map_of_ae continuous_endpoint (Q := fun y => ∃ γ : C(I, ℂ), IsPathIn K γ ∧
    γ 0 = x₀ ∧ γ 1 = y ∧ ((∀ t, γ t = x₀) ∨ ∀ᵐ t : I, cauchyDiff μ x₀ (γ t) ≠ 0)) h2
  rw [hlaw] at h3
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h3

/-- `μ`-almost every point of `K` is joined to `x₀` by a path of finite length in `K`. -/
theorem ae_exists_path (h : Represents μ x₀) :
    ∀ᵐ y : K ∂μ, ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = x₀ ∧ γ 1 = y ∧ lengthIn γ univ < ⊤ :=
  (ae_exists_path_aux h).mono fun _ ⟨γ, h1, h2, h3, _⟩ => ⟨γ, h1, h2, h3, lengthIn_lt_top h1 _⟩

end represents

/-! ### Simple arcs -/

/-- A path between two different points contains a simple arc with the same ends: an injective
Lipschitz map on `[0,1]` whose image lies in the image of the path. -/
theorem exists_simple_arc {γ : C(I, ℂ)} (hγ : ∃ L : ℝ≥0, LipschitzWith L γ) (hne : γ 0 ≠ γ 1) :
    ∃ α : C(I, ℂ), IsPathIn (range γ) α ∧ Function.Injective α ∧ α 0 = γ 0 ∧ α 1 = γ 1 := by
  obtain ⟨L, hL⟩ := hγ
  have hev : ∀ t : I, Continuous fun p : TimedPath => p.2 t := fun t =>
    (ContinuousEvalConst.continuous_eval_const t).comp continuous_snd
  let S : Set TimedPath := (goodPaths (γ 0) ∩ {p | p.1 ≤ L}) ∩
    ((⋂ t : I, {p | p.2 t ∈ range γ}) ∩ {p | p.2 1 = γ 1})
  have hS : IsCompact S := by
    refine (isCompact_goodPaths_le (γ 0) L).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun t => (isCompact_range γ.continuous).isClosed.preimage (hev t)
    · exact isClosed_eq (hev 1) continuous_const
  have hSne : S.Nonempty := ⟨(L, γ), ⟨⟨L.2, by simpa using hL, rfl⟩, le_refl (L : ℝ)⟩,
    mem_iInter.2 fun t => mem_range_self t, rfl⟩
  -- a path with the smallest Lipschitz constant
  obtain ⟨⟨l, α⟩, ⟨⟨⟨hl0, hα, hα0⟩, hlL⟩, hαr, hα1⟩, hmin⟩ :=
    hS.exists_isMinOn hSne continuous_fst.continuousOn
  replace hαr : ∀ t, α t ∈ range γ := fun t => mem_iInter.1 hαr t
  simp only at hl0 hα hα0
  replace hlL : l ≤ L := hlL
  replace hα1 : α 1 = γ 1 := hα1
  have hl : 0 < l := by
    refine lt_of_le_of_ne hl0 fun h0 => hne ?_
    have h1 := hα.dist_le_mul 0 1
    rw [← h0, Real.toNNReal_zero, NNReal.coe_zero, zero_mul, hα0, hα1] at h1
    exact dist_le_zero.1 h1
  refine ⟨α, ⟨⟨_, hα⟩, hαr⟩, ?_, hα0, hα1⟩
  have key : ∀ s t : I, s < t → α s ≠ α t := by
    intro s t hst heq
    -- the path without the loop between `s` and `t`
    have hst' : (s : ℝ) < t := hst
    set r : ℝ := t - s with hr
    have hr0 : 0 < r := sub_pos.2 hst'
    have hr1 : r ≤ 1 := by linarith [s.2.1, t.2.2]
    let f : ℝ → ℂ := ext α
    have hf : ∀ a b : ℝ, dist (f a) (f b) ≤ l * |a - b| := fun a b => by
      have := (lipschitzWith_ext hα).dist_le_mul a b
      rwa [Real.coe_toNNReal _ hl0, Real.dist_eq] at this
    have hfst : f s = f t := by simp only [f, ext_coe]; exact heq
    let g : ℝ → ℂ := fun u => if u ≤ s then f u else f (u + r)
    have hg : ∀ a b : ℝ, a ≤ b → dist (g a) (g b) ≤ l * (b - a) := fun a b hab => by
      simp only [g]
      by_cases hb : b ≤ s
      · rw [ite_eq_left (hab.trans hb), ite_eq_left hb]
        refine (hf _ _).trans (le_of_eq ?_)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
      · push Not at hb
        by_cases ha : a ≤ s
        · rw [ite_eq_left ha, ite_eq_right (not_le.2 hb)]
          refine (dist_triangle _ (f s) _).trans ?_
          have h1 := hf a s
          have h2 := hf t (b + r)
          rw [← hfst] at h2
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ha)] at h1
          rw [abs_sub_comm, abs_of_nonneg (by rw [hr]; linarith)] at h2
          have h3 : l * ((s : ℝ) - a) + l * (b + r - t) = l * (b - a) := by rw [hr]; ring
          linarith
        · rw [ite_eq_right ha, ite_eq_right (not_le.2 hb)]
          refine (hf _ _).trans (le_of_eq ?_)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    have h1r : 0 ≤ 1 - r := by linarith
    have hβ : LipschitzWith (l * (1 - r)).toNNReal fun u : I => g ((1 - r) * u) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hl0 h1r)]
      wlog hab : a ≤ b generalizing a b
      · rw [dist_comm, dist_comm a]; exact this b a (le_of_not_ge hab)
      have hab' : (a : ℝ) ≤ b := hab
      refine (hg _ _ (mul_le_mul_of_nonneg_left hab' h1r)).trans (le_of_eq ?_)
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab')]; ring
    let β : C(I, ℂ) := ⟨fun u => g ((1 - r) * u), hβ.continuous⟩
    have hβS : ((l * (1 - r), β) : TimedPath) ∈ S := by
      refine ⟨⟨⟨mul_nonneg hl0 h1r, hβ, ?_⟩, ?_⟩, mem_iInter.2 fun u => ?_, ?_⟩
      · change g ((1 - r) * ((0 : I) : ℝ)) = γ 0
        rw [Set.Icc.coe_zero, mul_zero]
        simp only [g]
        rw [ite_eq_left s.2.1, ← hα0]
        exact ext_coe α 0
      · change l * (1 - r) ≤ L
        nlinarith
      · change g _ ∈ range γ
        simp only [g]
        split_ifs
        · exact hαr _
        · exact hαr _
      · change g ((1 - r) * ((1 : I) : ℝ)) = γ 1
        rw [Set.Icc.coe_one, mul_one]
        simp only [g]
        split_ifs with h
        · have h1 : (t : ℝ) = 1 := le_antisymm t.2.2 (by rw [hr] at h; linarith)
          have h2 : t = 1 := Subtype.ext h1
          rw [show 1 - r = (s : ℝ) by rw [hr, h1]; ring, hfst, ← hα1, h2]
          exact ext_coe α 1
        · rw [sub_add_cancel, ← hα1]
          exact ext_coe α 1
    have h4 : l ≤ l * (1 - r) := hmin hβS
    nlinarith
  intro s t h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (key s t h1)
  · exact h1
  · exact absurd h.symm (key t s h1)

/-- **The question of Øksendal** (Problem 7.47 of Hayman and Lingham).  Let `K` be compact and let
`x₀ ∈ K` be a point that is not a peak point for `R(K)`.  Then there is a simple arc of finite
length in `K` that terminates at `x₀`. -/
theorem exists_arc_of_not_isPeakPoint {K : Set ℂ} [CompactSpace K] {x₀ : K}
    (hx : ¬ IsPeakPoint x₀) :
    ∃ α : C(I, ℂ), IsPathIn K α ∧ Function.Injective α ∧ α 1 = x₀ ∧ lengthIn α univ < ⊤ := by
  obtain ⟨μ, hμ, hr, h0⟩ := exists_represents_of_not_isPeakPoint hx
  have h1 : ∀ᵐ y ∂μ, y ≠ x₀ := by rw [ae_iff]; simpa using h0
  obtain ⟨y, ⟨γ, hγ, hγ0, hγ1, -⟩, hy⟩ := ((ae_exists_path hr).and h1).exists
  -- the path from `y` to `x₀`
  have hσ : LipschitzWith 1 (unitInterval.symm : I → I) := LipschitzWith.of_dist_le_mul fun s t => by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, unitInterval.coe_symm_eq,
      unitInterval.coe_symm_eq, dist_sub_left]
  obtain ⟨L, hL⟩ := hγ.1
  let δ : C(I, ℂ) := γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hδ : LipschitzWith (L * 1) δ := hL.comp hσ
  have hδ0 : δ 0 = y := by change γ (unitInterval.symm 0) = y; rw [unitInterval.symm_zero, hγ1]
  have hδ1 : δ 1 = x₀ := by change γ (unitInterval.symm 1) = x₀; rw [unitInterval.symm_one, hγ0]
  obtain ⟨α, ⟨h2, h3⟩, h4, -, h5⟩ := exists_simple_arc ⟨_, hδ⟩ (by
    rw [hδ0, hδ1]; exact fun h => hy (Subtype.ext h))
  have hα : IsPathIn K α := ⟨h2, fun t => by
    obtain ⟨s, hs⟩ := h3 t
    rw [← hs]
    exact hγ.2 _⟩
  exact ⟨α, hα, h4, h5.trans hδ1, lengthIn_lt_top hα _⟩

/-! ### Theorem 2 -/

/-- Two paths with a common end give a path between their starting points, and almost all times
stay in the same set. -/
lemma exists_join {K Q : Set ℂ} {γ₁ γ₂ : C(I, ℂ)} (h₁ : IsPathIn K γ₁) (h₂ : IsPathIn K γ₂)
    (he : γ₁ 1 = γ₂ 1) (hQ₁ : ∀ᵐ t : I, γ₁ t ∈ Q) (hQ₂ : ∀ᵐ t : I, γ₂ t ∈ Q) :
    ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 0 ∧ ∀ᵐ t : I, γ t ∈ Q := by
  obtain ⟨L₁, hL₁⟩ := h₁.1
  obtain ⟨L₂, hL₂⟩ := h₂.1
  let g : ℝ → ℂ := fun t => ext γ₁ (2 * t) + ext γ₂ (2 - 2 * t) - γ₁ 1
  have a1 : LipschitzWith 2 fun t : ℝ => 2 * t := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; simp
  have a2 : LipschitzWith 2 fun t : ℝ => 2 - 2 * t := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, show 2 - 2 * s - (2 - 2 * t) = -2 * (s - t) by ring, abs_mul]
    simp
  have hg : LipschitzWith (L₁ * 2 + L₂ * 2 + 0) g :=
    (((lipschitzWith_ext hL₁).comp a1).add ((lipschitzWith_ext hL₂).comp a2)).sub
      (LipschitzWith.const _)
  have hleft : ∀ t : ℝ, t ≤ 1 / 2 → g t = ext γ₁ (2 * t) := fun t ht => by
    have : ext γ₂ (2 - 2 * t) = γ₂ 1 := IccExtend_of_right_le _ _ (by linarith)
    simp only [g]
    rw [this, he]; ring
  have hright : ∀ t : ℝ, 1 / 2 ≤ t → g t = ext γ₂ (2 - 2 * t) := fun t ht => by
    have : ext γ₁ (2 * t) = γ₁ 1 := IccExtend_of_right_le _ _ (by linarith)
    simp only [g]
    rw [this]; ring
  let γ : C(I, ℂ) := ⟨fun t => g t, hg.continuous.comp continuous_subtype_val⟩
  refine ⟨γ, ⟨⟨_, hg.comp (LipschitzWith.subtype_val _)⟩, fun t => ?_⟩, ?_, ?_, ?_⟩
  · change g t ∈ K
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [hleft t h]; exact h₁.2 _
    · rw [hright t h]; exact h₂.2 _
  · change g ((0 : I) : ℝ) = _
    rw [hleft _ (by simp), Set.Icc.coe_zero, mul_zero]
    exact ext_coe γ₁ 0
  · change g ((1 : I) : ℝ) = _
    rw [hright _ (by simp; norm_num), Set.Icc.coe_one, mul_one, sub_self]
    exact ext_coe γ₂ 0
  · have null : ∀ γ' : C(I, ℂ), (∀ᵐ t : I, γ' t ∈ Q) →
        volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ext γ' s ∉ Q} = 0 := fun γ' h => by
      rw [ae_iff, unitInterval.volume_apply] at h
      refine measure_mono_null ?_ h
      rintro s ⟨hs, hsQ⟩
      refine ⟨⟨s, hs⟩, ?_, rfl⟩
      change γ' ⟨s, hs⟩ ∉ Q
      rwa [← ext_coe]
    have n1 := null γ₁ hQ₁
    have n2 := null γ₂ hQ₂
    have m1 : volume ((fun t : ℝ => 2 * t) ⁻¹' {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ext γ₁ s ∉ Q}) = 0 := by
      rw [Real.volume_preimage_mul_left two_ne_zero, n1, mul_zero]
    have m2 : volume ((fun t : ℝ => 2 - 2 * t) ⁻¹'
        {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ext γ₂ s ∉ Q}) = 0 := by
      have : (fun t : ℝ => 2 - 2 * t) ⁻¹' {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ext γ₂ s ∉ Q} =
          (fun t : ℝ => 2 * t) ⁻¹' ((fun t : ℝ => 2 - t) ⁻¹'
            {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ext γ₂ s ∉ Q}) := rfl
      rw [this, Real.volume_preimage_mul_left two_ne_zero,
        ((volume.measurePreserving_sub_left (2 : ℝ)).measure_preimage_emb
          (MeasurableEquiv.subLeft (2 : ℝ)).measurableEmbedding), n2, mul_zero]
    rw [ae_iff, unitInterval.volume_apply]
    refine measure_mono_null ?_ (measure_union_null m1 m2)
    rintro _ ⟨t, ht, rfl⟩
    change g t ∉ Q at ht
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · left
      rw [hleft t h] at ht
      exact ⟨⟨by linarith [t.2.1], by linarith⟩, ht⟩
    · right
      rw [hright t h] at ht
      exact ⟨⟨by linarith [t.2.2], by linarith⟩, ht⟩

section parts

variable {K : Set ℂ} [CompactSpace K]

/-- For every representing measure of a point `x` of the part `P` almost every point is the end of
a path from `x` that is in `P` at almost all times. -/
lemma ae_exists_path_in_part {P : Set K} (hP : IsGleasonPart P) {x : K} (hx : x ∈ P)
    {μ : Measure K} [IsProbabilityMeasure μ] (h : Represents μ x) :
    ∀ᵐ y : K ∂μ, ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ᵐ t : I, γ t ∈ Subtype.val '' P := by
  obtain ⟨p, rfl⟩ := hP
  filter_upwards [ae_exists_path_aux h] with y ⟨γ, h1, h2, h3, h4⟩
  refine ⟨γ, h1, h2, h3, ?_⟩
  rcases h4 with h4 | h4
  · exact Eventually.of_forall fun t => ⟨x, hx, (h4 t).symm⟩
  · filter_upwards [h4] with t ht
    obtain ⟨hz, hrel⟩ := gleasonRel_of_cauchyDiff_ne_zero h ht
    exact ⟨⟨γ t, hz⟩, gleasonRel_equivalence.trans hx hrel, rfl⟩

/-- **Theorem 2.** Let `P` be a Gleason part of `R(K)` and `x₀, y₀ ∈ P`.  There is a path `γ` of
finite length in `K` from `x₀` to `y₀` that has the length `0` outside `P`.  In particular `γ` lies
in the closure of `P`. -/
theorem gleason_path {P : Set K} (hP : IsGleasonPart P) {x₀ y₀ : K} (hx : x₀ ∈ P) (hy : y₀ ∈ P) :
    ∃ γ : C(I, ℂ), IsPathIn K γ ∧ γ 0 = x₀ ∧ γ 1 = y₀ ∧ lengthIn γ univ < ⊤ ∧
      lengthIn γ (Subtype.val '' P)ᶜ = 0 ∧ ∀ t, γ t ∈ closure (Subtype.val '' P) := by
  have hrel : GleasonRel x₀ y₀ := by
    obtain ⟨p, rfl⟩ := hP
    exact gleasonRel_equivalence.trans (gleasonRel_equivalence.symm hx) hy
  obtain ⟨μ, ν, hμ, hν, rμ, rν, hac, -⟩ := exists_common_measures hrel
  obtain ⟨z, ⟨γ₁, h1, h2, h3, h4⟩, γ₂, k1, k2, k3, k4⟩ :=
    ((ae_exists_path_in_part hP hx rμ).and (hac.ae_le (ae_exists_path_in_part hP hy rν))).exists
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_join h1 k1 (h3.trans k3.symm) h4 k4
  refine ⟨γ, g1, g2.trans h2, g3.trans k2, lengthIn_lt_top g1 _, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := g1.1
    refine le_antisymm ((lengthIn_le hL _).trans (le_of_eq ?_)) zero_le
    have : volume {t : I | γ t ∈ (Subtype.val '' P)ᶜ} = 0 := g4
    rw [this, mul_zero]
  · exact forall_mem_of_ae_mem isClosed_closure (g4.mono fun t ht => subset_closure ht)

end parts

/-- If the representing measure has no mass at `x₀`, then `μ`-almost every point of `K` is joined
to `x₀` by a simple arc of finite length in `K`. -/
theorem ae_exists_simple_arc {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {x₀ : K} (h : Represents μ x₀) (h0 : μ {x₀} = 0) :
    ∀ᵐ y : K ∂μ, ∃ α : C(I, ℂ), IsPathIn K α ∧ Function.Injective α ∧ α 0 = x₀ ∧ α 1 = y ∧
      lengthIn α univ < ⊤ := by
  have h1 : ∀ᵐ y ∂μ, y ≠ x₀ := by rw [ae_iff]; simpa using h0
  filter_upwards [ae_exists_path h, h1] with y ⟨γ, hγ, hγ0, hγ1, _⟩ hy
  obtain ⟨α, ⟨h2, h3⟩, h4, h5, h6⟩ := exists_simple_arc hγ.1 (by
    rw [hγ0, hγ1]; exact fun e => hy (Subtype.ext e.symm))
  have hα : IsPathIn K α := ⟨h2, fun t => by
    obtain ⟨s, hs⟩ := h3 t
    rw [← hs]
    exact hγ.2 _⟩
  exact ⟨α, hα, h4, h5.trans hγ0, h6.trans hγ1, lengthIn_lt_top hα _⟩

end NonPeakPointsFinitePaths
