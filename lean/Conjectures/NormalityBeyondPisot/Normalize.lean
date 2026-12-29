import Conjectures.NormalityBeyondPisot.IntervalLaw
import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Normalized restrictions

The probability on a compact interval obtained by normalizing a measure on the line, its dependence
on parameters, and continuity of normalized images of restricted laws.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

variable {p q : ℝ}

lemma isProbabilityMeasure_normalized {ρ : Measure ℝ} (h : ρ (Icc p q) ≠ 0 ∧ ρ (Icc p q) ≠ ∞) :
    IsProbabilityMeasure ((ρ (Icc p q))⁻¹ • ρ.comap ((↑) : Icc p q → ℝ)) := ⟨by
  rw [Measure.smul_apply, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h.1 h.2⟩

open Classical in
/-- The restriction of `ρ` to `[p, q]`, normalized to a probability. If the mass of the interval is
zero or infinite the value is the point mass at `d`. -/
noncomputable def normLaw (d : Icc p q) (ρ : Measure ℝ) : ILaw p q :=
  if h : ρ (Icc p q) ≠ 0 ∧ ρ (Icc p q) ≠ ∞ then
    ⟨(ρ (Icc p q))⁻¹ • ρ.comap (↑), isProbabilityMeasure_normalized h⟩
  else ⟨Measure.dirac d, inferInstance⟩

lemma onLine_injective : Function.Injective (onLine : ILaw p q → Measure ℝ) := fun L L' h => by
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := p) (b := q))
  refine Subtype.ext ?_
  have h1 := congrArg (Measure.comap ((↑) : Icc p q → ℝ)) h
  rwa [onLine_apply, onLine_apply, he.comap_map, he.comap_map] at h1

lemma coe_normLaw {d : Icc p q} {ρ : Measure ℝ} (h : ρ (Icc p q) ≠ 0 ∧ ρ (Icc p q) ≠ ∞) :
    (normLaw d ρ : Measure (Icc p q)) = (ρ (Icc p q))⁻¹ • ρ.comap (↑) := by
  have e : normLaw d ρ = ⟨(ρ (Icc p q))⁻¹ • ρ.comap (↑), isProbabilityMeasure_normalized h⟩ :=
    dite_eq_left h
  rw [e]; rfl

lemma onLine_normLaw {d : Icc p q} {ρ : Measure ℝ} (h0 : ρ (Icc p q) ≠ 0) (h1 : ρ (Icc p q) ≠ ∞) :
    onLine (normLaw d ρ) = (ρ (Icc p q))⁻¹ • ρ.restrict (Icc p q) := by
  rw [onLine_apply, coe_normLaw ⟨h0, h1⟩, Measure.map_smul, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap, Subtype.range_coe]
  exact measurable_subtype_coe.aemeasurable

lemma normLaw_of_not {d : Icc p q} {ρ : Measure ℝ} (h : ¬ (ρ (Icc p q) ≠ 0 ∧ ρ (Icc p q) ≠ ∞)) :
    normLaw d ρ = ⟨Measure.dirac d, inferInstance⟩ := dite_eq_right h

/-- The normalized law depends only on the restriction up to a factor. -/
lemma normLaw_eq_of_smul {d : Icc p q} {ρ ρ' : Measure ℝ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (h : ρ'.restrict (Icc p q) = c • ρ.restrict (Icc p q)) : normLaw d ρ' = normLaw d ρ := by
  have hm : ρ' (Icc p q) = c * ρ (Icc p q) := by
    have := congrArg (fun m : Measure ℝ => m univ) h
    simpa using this
  by_cases h1 : ρ (Icc p q) ≠ 0 ∧ ρ (Icc p q) ≠ ∞
  · refine onLine_injective ?_
    rw [onLine_normLaw h1.1 h1.2, onLine_normLaw (by rw [hm]; exact mul_ne_zero hc0 h1.1)
      (by rw [hm]; exact ENNReal.mul_ne_top hc h1.2), h, hm, smul_smul,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc, one_mul]
  · rw [normLaw_of_not h1, normLaw_of_not]
    rw [hm]
    rintro ⟨h2, h3⟩
    refine h1 ⟨fun h => h2 (by rw [h, mul_zero]), fun h => h3 (by rw [h, ENNReal.mul_top hc0])⟩

/-- Measurable dependence on a parameter. -/
lemma measurable_normLaw {A : Type*} [MeasurableSpace A] (d : Icc p q) {ρ : A → Measure ℝ}
    (hρ : Measurable ρ) : Measurable fun a => normLaw d (ρ a) := by
  have hI : Measurable fun a => ρ a (Icc p q) := (Measure.measurable_coe measurableSet_Icc).comp hρ
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  have hs' : MeasurableSet (((↑) : Icc p q → ℝ) '' s) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 hs
  have hset : MeasurableSet {a | ρ a (Icc p q) ≠ 0 ∧ ρ a (Icc p q) ≠ ∞} :=
    (hI (measurableSet_singleton 0).compl).inter (hI (measurableSet_singleton ∞).compl)
  classical
  have e : (fun a => (normLaw d (ρ a) : Measure (Icc p q)) s)
      = fun a => if ρ a (Icc p q) ≠ 0 ∧ ρ a (Icc p q) ≠ ∞
          then (ρ a (Icc p q))⁻¹ * ρ a (((↑) : Icc p q → ℝ) '' s) else Measure.dirac d s := by
    ext a
    split_ifs with h
    · rw [coe_normLaw h, Measure.smul_apply, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, smul_eq_mul]
    · rw [normLaw_of_not h]; rfl
  change Measurable fun a => (normLaw d (ρ a) : Measure (Icc p q)) s
  rw [e]
  exact Measurable.ite hset (hI.inv.mul ((Measure.measurable_coe hs').comp hρ)) measurable_const

section continuity

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace.PseudoMetrizableSpace A]

/-- Continuity of integrals of a bounded function that is continuous at almost every point. -/
theorem continuousAt_integral_onLine {θ : A → ILaw p q} {a₀ : A} (hθ : ContinuousAt θ a₀)
    {Φ : A × ℝ → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ r, |Φ r| ≤ C)
    (hc : ∀ᵐ v ∂(onLine (θ a₀)), ContinuousAt Φ (a₀, v)) :
    ContinuousAt (fun a => ∫ v, Φ (a, v) ∂(onLine (θ a))) a₀ := by
  have hm : ∀ a : A, Measurable fun v : ℝ => (a, v) := fun a => measurable_const.prodMk measurable_id
  have hprob : ∀ a, IsProbabilityMeasure ((onLine (θ a)).map fun v => (a, v)) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (hm a).aemeasurable).2 inferInstance
  set M : A → ProbabilityMeasure (A × ℝ) := fun a => ⟨(onLine (θ a)).map fun v => (a, v), hprob a⟩ with hM
  have h1 : Tendsto M (𝓝 a₀) (𝓝 (M a₀)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    have e : ∀ a, ∫ r, g r ∂(M a : Measure (A × ℝ)) = ∫ v, g (a, v) ∂(onLine (θ a)) := fun a =>
      integral_map (hm a).aemeasurable g.continuous.aestronglyMeasurable
    simp only [e]
    have h2 := continuous_integral_onLine (A := A × ILaw p q) (g := fun r => g (r.1.1, r.2))
      (g.continuous.comp (by fun_prop)) (lam := Prod.snd) continuous_snd
    exact (h2.tendsto (a₀, θ a₀)).comp (continuousAt_id.prodMk hθ)
  have h3 := tendsto_map_of_ae_continuousAt h1 hΦ (by
    change ∀ᵐ x ∂((onLine (θ a₀)).map fun v => (a₀, v)), ContinuousAt Φ x
    have hset : MeasurableSet {x | ContinuousAt Φ x} := measurableSet_of_continuousAt Φ
    exact (ae_map_iff (hm a₀).aemeasurable hset).2 hc)
  let cl : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-C) (min C x))
    (by fun_prop) |C| fun x => by
      rw [Real.norm_eq_abs, abs_le]
      have h4 := le_abs_self C
      have h5 := neg_abs_le C
      constructor
      · rcases le_total 0 C with h | h
        · exact le_trans (by linarith) (le_max_left _ _)
        · exact le_trans (by rw [abs_of_nonpos h] at *; linarith) (le_max_left _ _)
      · refine max_le (by linarith [neg_le_abs C]) ((min_le_left _ _).trans h4)
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 cl
  have e : ∀ a, ∫ x, cl x ∂((M a).map Φ : Measure ℝ) = ∫ v, Φ (a, v) ∂(onLine (θ a)) := by
    intro a
    rw [ProbabilityMeasure.toMeasure_map, integral_map hΦ.aemeasurable cl.continuous.aestronglyMeasurable]
    change ∫ x, cl (Φ x) ∂((onLine (θ a)).map fun v => (a, v)) = _
    rw [integral_map (hm a).aemeasurable (show Measurable fun x => cl (Φ x) from cl.continuous.measurable.comp hΦ).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h5 := abs_le.1 (hC (a, v))
    change max (-C) (min C (Φ (a, v))) = _
    rw [min_eq_right h5.2, max_eq_right h5.1]
  simp only [e] at h4
  exact h4

/-- The normalized image under `ψ` of the restriction of the law `θ` to `J`. -/
noncomputable def cutLaw {p' q' : ℝ} (d : Icc p' q') (θ : ILaw p q) (J : Set ℝ) (ψ : ℝ → ℝ) : ILaw p' q' :=
  normLaw d (((onLine θ).restrict J).map ψ)

omit [TopologicalSpace A] [BorelSpace A] [TopologicalSpace.PseudoMetrizableSpace A] in
lemma measurable_cutLaw {p' q' : ℝ} (d : Icc p' q') {θ : A → ILaw p q} (hθ : Measurable θ) {J : Set (A × ℝ)}
    (hJ : MeasurableSet J) {ψ : A × ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable fun a => cutLaw d (θ a) {v | (a, v) ∈ J} fun v => ψ (a, v) := by
  refine measurable_normLaw d (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  let K : Kernel A ℝ := Kernel.comap onLine θ hθ
  have : IsMarkovKernel K := by unfold K; infer_instance
  have h := Kernel.measurable_kernel_prodMk_left (κ := K) (hJ.inter (hψ hs))
  have e : ∀ a, (((onLine (θ a)).restrict {v | (a, v) ∈ J}).map fun v => ψ (a, v)) s
      = K a (Prod.mk a ⁻¹' (J ∩ ψ ⁻¹' s)) := fun a => by
    have h1 : Measurable fun v : ℝ => ψ (a, v) := hψ.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply h1 hs, Measure.restrict_apply (h1 hs), inter_comm]
    rfl
  simp only [e]
  exact h

/-- The normalized image of a restriction. -/
lemma onLine_normLaw_map {p' q' : ℝ} {d : Icc p' q'} {ρ : Measure ℝ} {J : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hJm : MeasurableSet J) (hJ : ∀ v ∈ J, ψ v ∈ Icc p' q') (h0 : ρ J ≠ 0) (h1 : ρ J ≠ ∞) :
    onLine (normLaw d ((ρ.restrict J).map ψ)) = (ρ J)⁻¹ • (ρ.restrict J).map ψ := by
  set ρ' := (ρ.restrict J).map ψ with hρ
  have hae : ∀ᵐ x ∂ρ', x ∈ Icc p' q' :=
    (ae_map_iff hψ.aemeasurable measurableSet_Icc).2 ((ae_restrict_iff' hJm).2 (Eventually.of_forall hJ))
  have hm : ρ' (Icc p' q') = ρ J := by
    rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hae, hρ, Measure.map_apply hψ .univ, preimage_univ, Measure.restrict_apply_univ]
  rw [onLine_normLaw (by rw [hm]; exact h0) (by rw [hm]; exact h1), hm,
    Measure.restrict_eq_self_of_ae_mem hae]

lemma onLine_cutLaw {p' q' : ℝ} {d : Icc p' q'} {θ : ILaw p q} {J : Set ℝ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hJm : MeasurableSet J) (hJ : ∀ v ∈ J, ψ v ∈ Icc p' q') (h0 : onLine θ J ≠ 0) :
    onLine (cutLaw d θ J ψ) = (onLine θ J)⁻¹ • ((onLine θ).restrict J).map ψ :=
  onLine_normLaw_map hψ hJm hJ h0 (measure_ne_top _ _)

/-- **Continuity of normalized cuts.** -/
theorem continuousAt_cutLaw {p' q' : ℝ} (d : Icc p' q') {θ : A → ILaw p q} {a₀ : A} (hθ : ContinuousAt θ a₀)
    {J : Set (A × ℝ)} (hJm : MeasurableSet J) {ψ : A × ℝ → ℝ} (hψ : Measurable ψ)
    (hJ : ∀ r ∈ J, ψ r ∈ Icc p' q') (h0 : onLine (θ a₀) {v | (a₀, v) ∈ J} ≠ 0)
    (hc : ∀ᵐ v ∂(onLine (θ a₀)), (a₀, v) ∉ frontier J ∧ ContinuousAt ψ (a₀, v)) :
    ContinuousAt (fun a => cutLaw d (θ a) {v | (a, v) ∈ J} fun v => ψ (a, v)) a₀ := by
  have hm1 : ∀ a : A, Measurable fun v : ℝ => (a, v) := fun a => measurable_const.prodMk measurable_id
  have hψa : ∀ a : A, Measurable fun v : ℝ => ψ (a, v) := fun a => hψ.comp (hm1 a)
  have hJa : ∀ a : A, MeasurableSet {v : ℝ | (a, v) ∈ J} := fun a => (hm1 a) hJm
  -- the numerators
  have key : ∀ G : ℝ → ℝ, Continuous G → ∀ C : ℝ, (∀ x, |G x| ≤ C) → ContinuousAt (fun a =>
      ∫ v, J.indicator (fun r => G (ψ r)) (a, v) ∂(onLine (θ a))) a₀ := by
    intro G hG C hC
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine continuousAt_integral_onLine hθ ((hG.measurable.comp hψ).indicator hJm) (C := C)
      (fun r => ?_) (hc.mono fun v hv => ?_)
    · by_cases hr : r ∈ J
      · rw [indicator_of_mem hr]; exact hC _
      · rw [indicator_of_notMem hr, abs_zero]; exact hC0
    · have h1 : ContinuousAt (fun r => G (ψ r)) (a₀, v) := hG.continuousAt.comp hv.2
      by_cases hr : (a₀, v) ∈ J
      · have hi : (a₀, v) ∈ interior J := by
          by_contra h; exact hv.1 ⟨subset_closure hr, h⟩
        refine h1.congr ?_
        filter_upwards [isOpen_interior.mem_nhds hi] with r hr
        rw [indicator_of_mem (interior_subset hr)]
      · have hi : (a₀, v) ∈ (closure J)ᶜ := fun h => hv.1 ⟨h, fun h' => hr (interior_subset h')⟩
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with r hr
        rw [indicator_of_notMem fun h => hr (subset_closure h)]
  have hval : ∀ G : ℝ → ℝ, Continuous G → ∀ a, ∫ v, J.indicator (fun r => G (ψ r)) (a, v) ∂(onLine (θ a))
      = ∫ x, G x ∂(((onLine (θ a)).restrict {v | (a, v) ∈ J}).map fun v => ψ (a, v)) := by
    intro G hG a
    rw [integral_map (hψa a).aemeasurable hG.aestronglyMeasurable,
      ← integral_indicator (hJa a)]
    rfl
  have hmass : ContinuousAt (fun a => (onLine (θ a)).real {v | (a, v) ∈ J}) a₀ := by
    refine (key (fun _ => 1) continuous_const 1 (by simp)).congr (Eventually.of_forall fun a => ?_)
    exact integral_indicator_one (hJa a)
  have hpos : 0 < (onLine (θ a₀)).real {v | (a₀, v) ∈ J} :=
    ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hev : ∀ᶠ a in 𝓝 a₀, 0 < (onLine (θ a)).real {v | (a, v) ∈ J} :=
    hmass.eventually (lt_mem_nhds hpos)
  have hpq : p' ≤ q' := d.2.1.trans d.2.2
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  set G : ℝ → ℝ := IccExtend hpq g with hG
  have hGc : Continuous G := g.continuous.Icc_extend'
  have hGb : ∀ x, |G x| ≤ ‖g‖ := fun x => g.norm_coe_le_norm _
  have e : ∀ a, 0 < (onLine (θ a)).real {v | (a, v) ∈ J} →
      ((onLine (θ a)).real {v | (a, v) ∈ J})⁻¹ * ∫ v, J.indicator (fun r => G (ψ r)) (a, v) ∂(onLine (θ a))
      = ∫ x, g x ∂(cutLaw d (θ a) {v | (a, v) ∈ J} (fun v => ψ (a, v)) : Measure (Icc p' q')) := by
    intro a ha
    have h2 : ∫ x, g x ∂(cutLaw d (θ a) {v | (a, v) ∈ J} (fun v => ψ (a, v)) : Measure (Icc p' q'))
        = ∫ x, G x ∂(onLine (cutLaw d (θ a) {v | (a, v) ∈ J} fun v => ψ (a, v))) := by
      rw [onLine_apply, integral_map measurable_subtype_coe.aemeasurable hGc.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hG, IccExtend_val]
    rw [h2, onLine_cutLaw (hψa a) (hJa a) (fun v hv => hJ (a, v) hv)
      (fun h => by rw [measureReal_def, h] at ha; simp at ha), integral_smul_measure, hval G hGc,
      ENNReal.toReal_inv, smul_eq_mul]
    rfl
  have hlim := (hmass.inv₀ hpos.ne').tendsto.mul (key G hGc _ hGb).tendsto
  simp only [Pi.inv_apply] at hlim
  rw [e a₀ hpos] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with a ha
  exact e a ha

end continuity

end NormalityBeyondPisot
