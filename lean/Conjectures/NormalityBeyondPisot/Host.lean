import Conjectures.NormalityBeyondPisot.HostLimit
import Conjectures.NormalityBeyondPisot.KSEntropy

/-!
# Positive entropy in an independent base

The Host type theorem for the greedy maps of two bases with irrational ratio of logarithms, its
extension to mixtures, and the rigidity of joint invariant probabilities.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- The greedy map as a map of the half-open unit interval. -/
noncomputable def unitMap (a : ℝ) (x : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨greedy a x, greedy_nonneg a x, greedy_lt_one a x⟩

lemma measurable_unitMap (a : ℝ) : Measurable (unitMap a) :=
  ((measurable_greedy a).comp measurable_subtype_coe).subtype_mk

section source

variable {a : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (h01 : μ (Ico (0 : ℝ) 1)ᶜ = 0)
include h01

omit [IsProbabilityMeasure μ] in
lemma map_comap_unit : (μ.comap ((↑) : Ico (0 : ℝ) 1 → ℝ)).map (↑) = μ := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem h01

lemma isProbabilityMeasure_comap : IsProbabilityMeasure (μ.comap ((↑) : Ico (0 : ℝ) 1 → ℝ)) := by
  refine (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 ?_
  rw [map_comap_unit h01]; infer_instance

omit [IsProbabilityMeasure μ] in
lemma ergodic_unitMap (h : Ergodic (greedy a) μ) :
    Ergodic (unitMap a) (μ.comap ((↑) : Ico (0 : ℝ) 1 → ℝ)) := by
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  set ν := μ.comap ((↑) : Ico (0 : ℝ) 1 → ℝ)
  have hν : ν.map (↑) = μ := map_comap_unit h01
  have hm := measurable_unitMap a
  have hS : MeasurePreserving (unitMap a) ν ν := by
    refine ⟨hm, ?_⟩
    refine Measure.ext fun B hB => ?_
    have h1 : ∀ C : Set (Ico (0 : ℝ) 1), ν C = μ ((↑) '' C) := fun C => by
      rw [← hν, he.map_apply, preimage_image_eq _ Subtype.val_injective]
    rw [Measure.map_apply hm hB, h1 B, ← h.measure_preimage (he.measurableSet_image.2 hB).nullMeasurableSet,
      ← hν, he.map_apply]
    congr 1
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · exact fun hx => ⟨unitMap a x, hx, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      have : z = unitMap a x := Subtype.ext hzx
      rwa [← this]
  · refine Ergodic.of_preimage_eq hS fun A hA hinv => ?_
    set B : Set ℝ := greedy a ⁻¹' ((↑) '' A) with hB
    have hmem : ∀ x : ℝ, x ∈ B ↔ (⟨greedy a x, greedy_nonneg a x, greedy_lt_one a x⟩ : Ico (0 : ℝ) 1) ∈ A := by
      intro x
      constructor
      · rintro ⟨z, hz, hzx⟩
        have : z = ⟨greedy a x, greedy_nonneg a x, greedy_lt_one a x⟩ := Subtype.ext hzx
        rwa [← this]
      · exact fun hx => ⟨_, hx, rfl⟩
    have hBm : MeasurableSet B := (measurable_greedy a) (he.measurableSet_image.2 hA)
    have hBinv : greedy a ⁻¹' B = B := by
      ext x
      rw [mem_preimage, hmem, hmem]
      have := Set.ext_iff.1 hinv ⟨greedy a x, greedy_nonneg a x, greedy_lt_one a x⟩
      exact this
    have hAB : (↑) ⁻¹' B = A := by
      ext x
      rw [mem_preimage, hmem]
      exact Set.ext_iff.1 hinv x
    have h1 := h.toPreErgodic.ae_empty_or_univ hBm.nullMeasurableSet (by rw [hBinv])
    rw [← hν] at h1
    rw [← hAB, eventuallyEmptyOrUniv_iff']
    rcases h1 with h1 | h1
    · left
      rw [ae_eq_empty] at h1 ⊢
      rwa [he.map_apply] at h1
    · right
      rw [ae_eq_univ] at h1 ⊢
      rwa [he.map_apply] at h1

/-- **The source process of a positive entropy probability.** -/
theorem exists_digitSource (ha : 1 < a) (h : Ergodic (greedy a) μ) (hent : 0 < ksEntropy (greedy a) μ) :
    ∃ (P : Measure (ℕ → Ico (0 : ℝ) 1)) (E : ℕ → (ℕ → Ico (0 : ℝ) 1) → Fin (⌊a⌋₊ + 1))
      (lam : (ℕ → Ico (0 : ℝ) 1) → Law), IsProbabilityMeasure P ∧
      DigitSource a P (extMap (unitMap a)) (fun ω => (ω 0 : ℝ)) E lam ∧ P.map (fun ω => (ω 0 : ℝ)) = μ := by
  have : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  have : StandardBorelSpace (Ico (0 : ℝ) 1) := (measurableSet_Ico).standardBorel
  have hν := isProbabilityMeasure_comap h01
  have hT := ergodic_unitMap h01 h
  obtain ⟨P, hP, hR⟩ := exists_extension hT.toMeasurePreserving
  have hS := ergodic_extMap hR hT
  set y : (ℕ → Ico (0 : ℝ) 1) → ℝ := fun ω => (ω 0 : ℝ) with hy
  have hym : Measurable y := measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hyμ : P.map y = μ := by
    have h1 := ext_map_apply hR hT.measurable 0
    rw [← map_comap_unit h01, ← h1, Measure.map_map measurable_subtype_coe (measurable_pi_apply 0)]; rfl
  set E : ℕ → (ℕ → Ico (0 : ℝ) 1) → Fin (⌊a⌋₊ + 1) := fun n ω => digit a (ω n) with hE
  have hEm : ∀ n, Measurable (E n) := fun n =>
    (measurable_digit a).comp (measurable_subtype_coe.comp (measurable_pi_apply n))
  have hshift : ∀ n ω, E (n + 1) (extMap (unitMap a) ω) = E n ω := fun n ω => rfl
  have hle := history_le hEm
  obtain ⟨lam, hlam⟩ := exists_isCondLaw (P := P) hle hym fun ω => ⟨(ω 0).2.1, (ω 0).2.2.le⟩
  refine ⟨P, E, lam, hP, ?_, hyμ⟩
  refine ⟨ha, hS, hym, fun ω => (ω 0).2, fun ω => rfl, fun ω => rfl, hEm, hshift, hlam, ?_⟩
  -- positivity of the entropy of a digit given the past
  obtain ⟨n, D, c, hD, hc0, hc⟩ := exists_of_ksEntropy_pos hent
  obtain ⟨-, h2⟩ := info_past_isLittleO hS.toMeasurePreserving (hEm 0) hle (history_comap hshift)
    (measurable_lastSymbols hEm) lastSymbols_mono iSup_lastSymbols (block_eq_lastSymbols hshift)
  refine lt_of_lt_of_le hc0 (le_digit_rate ha h01 h.toMeasurePreserving hD hc (h2.congr fun m => ?_))
  congr 1
  rw [← hyμ, H_map hym (measurable_block (measurable_greedy a) (measurable_digit a) m)]
  congr 1
  funext ω i
  simp only [block, hE, hy, extMap_iterate_zero]
  congr 1
  generalize i.1 = j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

end source

/-- The derivative of a `C¹` diffeomorphism of the line does not vanish. -/
lemma deriv_ne_zero_of_diffeo {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) (u : ℝ) :
    deriv f u ≠ 0 := by
  intro h0
  have h1 : HasDerivAt f 0 u := h0 ▸ (hf.differentiable one_ne_zero u).hasDerivAt
  have h2 := (hf'.differentiable one_ne_zero (f u)).hasDerivAt
  have h3 := h2.comp u h1
  have h4 : (f.symm ∘ f) = id := by ext x; simp
  rw [h4, mul_zero] at h3
  exact zero_ne_one (h3.unique (hasDerivAt_id u))

variable {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hirr : Irrational (logb b a))
include ha hb hirr

/-- **Positive entropy in an independent base** (Theorem of `HOST.md`). Let `a, b > 1` with
`log_b a` irrational and let `μ` be an ergodic invariant probability of positive entropy for the
greedy map `T_a` on `[0, 1)`. For every `C¹` diffeomorphism `f` of the line and `μ`-almost every
`x` the orbit `T_b^k (f x)`, `k ≥ 1`, equidistributes for the Rényi–Parry probability `P_b`. -/
theorem host_equidistribution {μ : Measure ℝ} [IsProbabilityMeasure μ] (h01 : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (herg : Ergodic (greedy a) μ) (hent : 0 < ksEntropy (greedy a) μ) {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  have : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  have : StandardBorelSpace (Ico (0 : ℝ) 1) := (measurableSet_Ico).standardBorel
  obtain ⟨P, E, lam, hP, hs, hy⟩ := exists_digitSource h01 ha herg hent
  have h := hs.equidistributes hb hirr hf (deriv_ne_zero_of_diffeo hf hf')
  rwa [hy] at h

omit ha hirr in
/-- Equidistribution of the orbit of `f x` is a measurable property of `x`. -/
lemma measurableSet_equidistributes {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet {x | Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b)} := by
  have hP := isProbabilityMeasure_parry hb
  obtain ⟨G, hG⟩ := exists_countable_tests (E := ℝ) (K := Icc (0 : ℝ) 1) isCompact_Icc
  have hK : ∀ᵐ x ∂(parry b), x ∈ Icc (0 : ℝ) 1 := parry_compl_Icc
  have e : {x | Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b)}
      = ⋂ n, {x | Tendsto (PisotRajchmanNormality.avg fun k => G n ((greedy b)^[k] (f x))) atTop
        (𝓝 (∫ y, G n y ∂(parry b)))} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h n => h (G n), fun h g => ?_⟩
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := hG g (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (h n) (ε / 4) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    have h2 : |PisotRajchmanNormality.avg (fun k => g ((greedy b)^[k] (f x))) N
        - PisotRajchmanNormality.avg (fun k => G n ((greedy b)^[k] (f x))) N| ≤ ε / 4 := by
      rw [PisotRajchmanNormality.avg, PisotRajchmanNormality.avg, ← smul_sub, ← Finset.sum_sub_distrib,
        smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · simp; positivity
      · have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
        rw [inv_mul_le_iff₀ hN']
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε / 4) fun k hk => ?_).trans ?_)
        · have h3 := Sampling.iterate_mem_unit (b := b) (Finset.mem_Icc.1 hk).1 (f x)
          exact (hn _ ⟨h3.1, h3.2.le⟩).le
        · rw [Nat.card_Icc]; simp
    have h3 : |∫ y, g y ∂(parry b) - ∫ y, G n y ∂(parry b)| ≤ ε / 4 := by
      rw [← integral_sub (g.integrable _) ((G n).integrable _)]
      have := norm_integral_le_of_norm_le_const (μ := parry b) (f := fun y => g y - G n y) (C := ε / 4)
        (hK.mono fun y hy => (hn y hy).le)
      simpa using this
    rw [Real.dist_eq] at h1 ⊢
    have h4 := abs_lt.1 h1
    have h5 := abs_le.1 h2
    have h6 := abs_le.1 h3
    exact abs_lt.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2],
      by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]⟩
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_tendsto _ fun N => ?_
  simp only [PisotRajchmanNormality.avg, smul_eq_mul]
  exact (Finset.measurable_sum _ fun k _ =>
    (G n).continuous.measurable.comp (((measurable_greedy b).iterate k).comp hf)).const_mul _

/-- **Mixtures of ergodic sources of positive entropy.** The conclusion holds for a probability `μ`
that is a mixture `∫ κ_ω dτ(ω)` of probabilities on `[0, 1)`, almost all of which are ergodic,
invariant and of positive entropy for `T_a`. -/
theorem host_equidistribution_mixture {W : Type*} [MeasurableSpace W] {τ : Measure W} [SFinite τ]
    {κ : Kernel W ℝ} [IsMarkovKernel κ] {μ : Measure ℝ} (hμ : κ ∘ₘ τ = μ)
    (h : ∀ᵐ w ∂τ, κ w (Ico (0 : ℝ) 1)ᶜ = 0 ∧ Ergodic (greedy a) (κ w) ∧ 0 < ksEntropy (greedy a) (κ w))
    {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  rw [← hμ]
  refine Measure.ae_comp_of_ae_ae (measurableSet_equidistributes hb hf.continuous.measurable) ?_
  filter_upwards [h] with w hw
  exact host_equidistribution ha hb hirr hw.1 hw.2.1 hw.2.2 hf hf'

omit ha hirr in
/-- An invariant probability with equidistributed orbits is the Parry measure. -/
lemma eq_parry_of_equidistributes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hinv : MeasurePreserving (greedy b) μ μ)
    (h : ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] x) (parry b)) : μ = parry b := by
  have hP := isProbabilityMeasure_parry hb
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hm : ∀ k, Measurable fun x => g ((greedy b)^[k] x) := fun k =>
    g.continuous.measurable.comp ((measurable_greedy b).iterate k)
  have hi : ∀ k, Integrable (fun x => g ((greedy b)^[k] x)) μ := fun k =>
    Integrable.of_bound (hm k).aestronglyMeasurable ‖g‖ (Eventually.of_forall fun x => g.norm_coe_le_norm _)
  have h1 : Tendsto (fun N : ℕ => ∫ x, PisotRajchmanNormality.avg (fun k => g ((greedy b)^[k] x)) N ∂μ) atTop
      (𝓝 (∫ _, (∫ y, g y ∂(parry b)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun N => ?_) (integrable_const _)
      (fun N => Eventually.of_forall fun x => ?_) (h.mono fun x hx => hx g)
    · simp only [PisotRajchmanNormality.avg, smul_eq_mul]
      exact ((Finset.measurable_sum _ fun k _ => hm k).const_mul _).aestronglyMeasurable
    · rw [PisotRajchmanNormality.avg, norm_smul, norm_inv, Real.norm_natCast]
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · simp
      · have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
        rw [inv_mul_le_iff₀ hN']
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖g‖
          fun k _ => g.norm_coe_le_norm _).trans ?_)
        rw [Nat.card_Icc]; simp
  rw [integral_const, probReal_univ, one_smul] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [eventually_gt_atTop 0] with N hN0
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [PisotRajchmanNormality.avg, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  have h2 : ∀ k, ∫ x, g ((greedy b)^[k] x) ∂μ = ∫ x, g x ∂μ := fun k => by
    have := (hinv.iterate k).map_eq
    conv_rhs => rw [← this]
    rw [integral_map ((measurable_greedy b).iterate k).aemeasurable g.continuous.aestronglyMeasurable]
  rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  field_simp

/-- **Rigidity of joint invariant probabilities.** A probability invariant for both greedy maps that
is a mixture of `T_a`-ergodic probabilities on `[0, 1)`, almost all of positive entropy, is `P_b`,
and it is also `P_a`. -/
theorem joint_invariant_eq_parry {W : Type*} [MeasurableSpace W] {τ : Measure W} [SFinite τ]
    {κ : Kernel W ℝ} [IsMarkovKernel κ] {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : κ ∘ₘ τ = μ)
    (h : ∀ᵐ w ∂τ, κ w (Ico (0 : ℝ) 1)ᶜ = 0 ∧ Ergodic (greedy a) (κ w) ∧ 0 < ksEntropy (greedy a) (κ w))
    (hinva : MeasurePreserving (greedy a) μ μ) (hinvb : MeasurePreserving (greedy b) μ μ) :
    μ = parry b ∧ μ = parry a := by
  have h1 := host_equidistribution_mixture ha hb hirr hμ h (f := Equiv.refl ℝ) contDiff_id contDiff_id
  have h2 := eq_parry_of_equidistributes hb hinvb h1
  refine ⟨h2, ?_⟩
  refine BugeaudCantorSelfNormal.eq_parry ha ?_ ?_ hinva.map_eq
  · rw [h2]; exact parry_compl_Icc
  · rw [h2]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

end NormalityBeyondPisot
