import Conjectures.FinelyOpenFinitePaths.Energy
import Conjectures.FinelyOpenFinitePaths.Paths
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The law of the gradient paths

The gradient paths that belong to a smooth function `U` with `ΔU = σ - κ` give a probability measure
on the space of paths.  The endpoints have density `σ`, the paths start in the support of `κ`, and
integrals along the paths are bounded by integrals of `‖∇U‖`.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient unitInterval

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- Integrals along a path of speed `ℓ`. -/
noncomputable def along (ρ : Eu n → ℝ≥0∞) (q : C(I, Eu n) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal q.2 * ∫⁻ p in Icc (0 : ℝ) 1, ρ (ext q.1 p)

lemma measurable_ext_comp {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable fun r : (C(I, Eu n) × ℝ) × ℝ => ρ (ext r.1.1 r.2) :=
  hρ.comp (continuous_ext.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

lemma measurable_along {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) : Measurable (along ρ) :=
  (ENNReal.measurable_ofReal.comp measurable_snd).mul (measurable_ext_comp hρ).lintegral_prod_right'

/-- What is needed of the law of the gradient paths. -/
structure IsPathLaw (U : Eu n → ℝ) (A : Set (Eu n)) (P : Measure (C(I, Eu n) × ℝ)) : Prop where
  start : ∀ᵐ q ∂P, q.1 0 ∈ A
  nonneg : ∀ᵐ q ∂P, 0 ≤ q.2
  lipschitz : ∀ᵐ q ∂P, LipschitzWith q.2.toNNReal q.1
  anti : ∀ᵐ q ∂P, Antitone fun p : I => U (q.1 p)
  along_le : ∀ ρ : Eu n → ℝ≥0∞, Measurable ρ → ∫⁻ q, along ρ q ∂P ≤ ∫⁻ y, ρ y * ‖∇ U y‖ₑ

lemma continuous_eval_fst (p : I) : Continuous fun q : C(I, Eu n) × ℝ => q.1 p :=
  (continuous_eval_const p).comp continuous_fst

lemma isClosed_lipschitz : IsClosed {q : C(I, Eu n) × ℝ | LipschitzWith q.2.toNNReal q.1} := by
  have : {q : C(I, Eu n) × ℝ | LipschitzWith q.2.toNNReal q.1} =
      ⋂ (p : I) (p' : I), {q | dist (q.1 p) (q.1 p') ≤ max q.2 0 * dist p p'} := by
    ext q
    simp only [mem_iInter]
    exact lipschitzWith_iff_dist_le_mul
  rw [this]
  exact isClosed_iInter fun p => isClosed_iInter fun p' => isClosed_le
    ((continuous_eval_fst p).dist (continuous_eval_fst p'))
    ((continuous_snd.max continuous_const).mul continuous_const)

lemma isClosed_antitone {U : Eu n → ℝ} (hU : Continuous U) :
    IsClosed {q : C(I, Eu n) × ℝ | Antitone fun p : I => U (q.1 p)} := by
  have : {q : C(I, Eu n) × ℝ | Antitone fun p : I => U (q.1 p)} =
      ⋂ (p : I) (p' : I) (_ : p ≤ p'), {q | U (q.1 p') ≤ U (q.1 p)} := by
    ext q
    simp only [mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun p => isClosed_iInter fun p' => isClosed_iInter fun _ => isClosed_le
    (hU.comp (continuous_eval_fst p')) (hU.comp (continuous_eval_fst p))

/-- The law of the gradient paths exists. -/
theorem IsAdm.exists_law {c : Eu n} {R : ℝ} {U κ : Eu n → ℝ} (h : IsAdm c R U κ) {D : ℝ≥0}
    (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) {A : Set (Eu n)} (hA : IsClosed A)
    (hAκ : ∀ z ∉ A, κ z = 0)
    (hσ : ∫⁻ z, ENNReal.ofReal (Δ U z + κ z) = 1) :
    ∃ P : ProbabilityMeasure (C(I, Eu n) × ℝ), IsPathLaw U A P ∧
      (P : Measure (C(I, Eu n) × ℝ)).map (fun q => q.1 1) =
        volume.withDensity fun z => ENNReal.ofReal (Δ U z + κ z) := by
  have hc := h.compact
  obtain ⟨⟨K, hK⟩, C, hC⟩ := exists_lipschitz_gradient h.smooth hc
  obtain ⟨Φ, hΦ⟩ := exists_isFlow hK hC
  have hσc : Continuous fun z => Δ U z + κ z := (continuous_lap h.smooth).add h.cont
  have hdm : Measurable fun z => ENNReal.ofReal (Δ U z + κ z) :=
    ENNReal.measurable_ofReal.comp hσc.measurable
  set ν := volume.withDensity fun z => ENNReal.ofReal (Δ U z + κ z) with hν
  have hν1 : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hσ]⟩
  let F : Eu n → C(I, Eu n) × ℝ := fun z => (hΦ.path hK A z, len (∇ U) Φ A z)
  have hF : Measurable F := (hΦ.measurable_path hK hC hA).prodMk (hΦ.measurable_len hK hC hA)
  have hreach := ae_reaches h.smooth hc hκ hκc h.kappa_nonneg h.sigma_nonneg hΦ hAκ
  have hanti : ∀ z, Antitone fun p : I => U (hΦ.path hK A z p) := by
    intro z p q hpq
    have hmono : Monotone fun s => U (Φ z s) := by
      have hd : ∀ s, HasDerivAt (fun s => U (Φ z s)) (fderiv ℝ U (Φ z s) (∇ U (Φ z s))) s :=
        fun s => ((h.smooth.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hΦ.deriv z s)
      refine monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => ?_
      rw [(hd s).deriv, clm_eq_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [gradient_apply]; exact mul_self_nonneg _
    exact hmono (hΦ.par_anti hK z p.2.1 hpq)
  refine ⟨⟨ν.map F, ⟨by
    rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (ae_map_iff hF.aemeasurable ?_).2 (hreach.mono fun z hz => hΦ.path_zero hK hA hz)
    exact (hA.preimage (continuous_eval_fst 0)).measurableSet
  · refine (ae_map_iff hF.aemeasurable ?_).2 (Eventually.of_forall fun z => hΦ.len_nonneg hK z)
    exact measurableSet_le measurable_const measurable_snd
  · refine (ae_map_iff hF.aemeasurable isClosed_lipschitz.measurableSet).2
      (Eventually.of_forall fun z => LipschitzWith.of_dist_le_mul fun p q => ?_)
    rw [Real.coe_toNNReal _ (hΦ.len_nonneg hK z)]
    exact hΦ.dist_par hK z p q
  · exact (ae_map_iff hF.aemeasurable (isClosed_antitone h.smooth.continuous).measurableSet).2
      (Eventually.of_forall hanti)
  · intro ρ hρ
    refine (lintegral_map (measurable_along hρ) hF).trans_le ?_
    have hg : Measurable fun z => along ρ (F z) := (measurable_along hρ).comp hF
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hdm hg]
    refine le_trans (lintegral_mono fun z => mul_le_mul_right (hΦ.lintegral_path hK z ρ) _)
      (occupation_le h.smooth hc hκ hκc h.kappa_nonneg h.sigma_nonneg hΦ hAκ
        (hρ.mul (measurable_gradient h.smooth)))
  · have h1 : Measurable fun q : C(I, Eu n) × ℝ => q.1 1 :=
      (continuous_eval_fst 1).measurable
    refine (Measure.map_map h1 hF).trans ?_
    have h2 : (fun q : C(I, Eu n) × ℝ => q.1 1) ∘ F = id := funext fun z => hΦ.path_one hK z
    rw [h2, Measure.map_id]

/-- Integrals along the part of the path with parameter in `[a, 1]`. -/
noncomputable def alongFrom (a : ℝ) (ρ : Eu n → ℝ≥0∞) (q : C(I, Eu n) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal q.2 * ∫⁻ p in Icc a 1, ρ (ext q.1 p)

namespace IsPathLaw
variable {U : Eu n → ℝ} {A : Set (Eu n)} {P : Measure (C(I, Eu n) × ℝ)}

lemma ext_anti {q : C(I, Eu n) × ℝ} (h : Antitone fun p : I => U (q.1 p)) :
    Antitone fun p : ℝ => U (ext q.1 p) := fun _ _ hpq => h (monotone_projIcc _ hpq)

/-- The Markov inequality for integrals along the paths. -/
lemma markov (h : IsPathLaw U A P) {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) {B : Set (Eu n)}
    (hB : MeasurableSet B) {E : Set (C(I, Eu n) × ℝ)} {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ∞)
    (hE : ∀ q ∈ E, 0 ≤ q.2 → (Antitone fun p : I => U (q.1 p)) → ε ≤ along (B.indicator ρ) q) :
    P E ≤ (∫⁻ y in B, ρ y * ‖∇ U y‖ₑ) / ε := by
  have hm : Measurable (B.indicator ρ) := hρ.indicator hB
  have h1 : P E ≤ P {q | ε ≤ along (B.indicator ρ) q} := by
    refine measure_mono_ae ?_
    filter_upwards [h.nonneg, h.anti] with q h1 h2 hq using hE q hq h1 h2
  refine h1.trans ((ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl hε')).2 ?_)
  rw [mul_comm]
  refine (mul_meas_ge_le_lintegral₀ (measurable_along hm).aemeasurable ε).trans
    ((h.along_le _ hm).trans (le_of_eq ?_))
  rw [← lintegral_indicator hB]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B
  · simp [hy]
  · simp [hy]

lemma length (h : IsPathLaw U A P) {L : ℝ} (hL : 0 < L) :
    P {q | L < q.2} ≤ (∫⁻ y, ‖∇ U y‖ₑ) / ENNReal.ofReal L := by
  have := h.markov (ρ := 1) measurable_one MeasurableSet.univ (E := {q | L < q.2})
    (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top fun q hq _ _ => by
      simp only [along, indicator_univ, Pi.one_apply, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hq)
  simpa using this

lemma low (h : IsPathLaw U A P) (hU : Continuous U) {b t η : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) : P {q | U (ext q.1 b) < t ∧ η < (1 - b) * q.2} ≤
      (∫⁻ y in {y | U y < t}, ‖∇ U y‖ₑ) / ENNReal.ofReal η := by
  have := h.markov (ρ := 1) measurable_one (isOpen_lt hU continuous_const).measurableSet
    (B := {y | U y < t}) (E := {q | U (ext q.1 b) < t ∧ η < (1 - b) * q.2})
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top fun q hq h0 ha => by
      calc ENNReal.ofReal η ≤ ENNReal.ofReal (q.2 * (1 - b)) :=
            ENNReal.ofReal_le_ofReal (by linarith [hq.2])
        _ = ENNReal.ofReal q.2 * ∫⁻ _ in Icc b 1, (1 : ℝ≥0∞) := by
            rw [setLIntegral_one, Real.volume_Icc, ENNReal.ofReal_mul h0]
        _ = ENNReal.ofReal q.2 * ∫⁻ p in Icc b 1, {y | U y < t}.indicator (1 : Eu n → ℝ≥0∞) (ext q.1 p) := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Icc fun p hp => ?_
            exact (indicator_of_mem (show ext q.1 p ∈ {y | U y < t} from
              (ext_anti ha hp.1).trans_lt hq.1) (1 : Eu n → ℝ≥0∞)).symm
        _ ≤ _ := mul_le_mul_right (lintegral_mono_set (Icc_subset_Icc hb.1 le_rfl)) _
  simpa using this

lemma high (h : IsPathLaw U A P) (hU : Continuous U) {a T η : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) : P {q | T ≤ U (ext q.1 a) ∧ η < a * q.2} ≤
      (∫⁻ y in {y | T ≤ U y}, ‖∇ U y‖ₑ) / ENNReal.ofReal η := by
  have := h.markov (ρ := 1) measurable_one (isClosed_le continuous_const hU).measurableSet
    (B := {y | T ≤ U y}) (E := {q | T ≤ U (ext q.1 a) ∧ η < a * q.2})
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top fun q hq h0 han => by
      calc ENNReal.ofReal η ≤ ENNReal.ofReal (q.2 * a) :=
            ENNReal.ofReal_le_ofReal (by linarith [hq.2])
        _ = ENNReal.ofReal q.2 * ∫⁻ _ in Icc 0 a, (1 : ℝ≥0∞) := by
            rw [setLIntegral_one, Real.volume_Icc, ENNReal.ofReal_mul h0, sub_zero]
        _ = ENNReal.ofReal q.2 * ∫⁻ p in Icc 0 a, {y | T ≤ U y}.indicator (1 : Eu n → ℝ≥0∞) (ext q.1 p) := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Icc fun p hp => ?_
            exact (indicator_of_mem (show ext q.1 p ∈ {y | T ≤ U y} from
              hq.1.trans (ext_anti han hp.2)) (1 : Eu n → ℝ≥0∞)).symm
        _ ≤ _ := mul_le_mul_right (lintegral_mono_set (Icc_subset_Icc le_rfl ha.2)) _
  simpa using this

lemma density (h : IsPathLaw U A P) (hU : Continuous U) {a T η M : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) (hM : 0 < M) {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) :
    P {q | η < a * q.2 ∧ ENNReal.ofReal M < alongFrom a ρ q} ≤
      (∫⁻ y in {y | T ≤ U y}, ‖∇ U y‖ₑ) / ENNReal.ofReal η +
        (∫⁻ y in {y | U y < T}, ρ y * ‖∇ U y‖ₑ) / ENNReal.ofReal M := by
  have h1 := h.markov hρ (isOpen_lt hU continuous_const).measurableSet
    (B := {y | U y < T}) (E := {q | U (ext q.1 a) < T ∧ ENNReal.ofReal M < alongFrom a ρ q})
    (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top fun q hq h0 han => by
      refine hq.2.le.trans ?_
      refine (le_of_eq ?_).trans
        (mul_le_mul_right (lintegral_mono_set (Icc_subset_Icc ha.1 le_rfl)) _)
      rw [alongFrom]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun p hp => ?_
      exact (indicator_of_mem (show ext q.1 p ∈ {y | U y < T} from
        (ext_anti han hp.1).trans_lt hq.1) _).symm
  refine le_trans (measure_mono fun q hq => ?_) ((measure_union_le _ _).trans
    (add_le_add (h.high hU ha hη) h1))
  rcases lt_or_ge (U (ext q.1 a)) T with h2 | h2
  · exact Or.inr ⟨h2, hq.2⟩
  · exact Or.inl ⟨h2, hq.1⟩

end IsPathLaw

end FinelyOpenFinitePaths
