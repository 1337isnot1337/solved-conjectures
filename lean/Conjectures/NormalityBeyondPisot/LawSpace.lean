import Conjectures.NormalityBeyondPisot.IntervalLaw
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The space of probability laws on the unit interval

The identity kernel on laws, continuity of integration against a law, and a criterion for absolute continuity
with respect to the product of the own marginal with the kernel.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

/-- Probability laws on `[0, 1]`, with the weak topology. -/
abbrev Law := ILaw 0 1

/-- The identity kernel from laws to the line. -/
noncomputable abbrev ofLaw : Kernel Law ℝ := onLine

lemma ofLaw_ae (L : Law) : ∀ᵐ y ∂(ofLaw L), y ∈ Icc (0 : ℝ) 1 := onLine_ae L

/-- Integration against a continuously varying law. -/
lemma continuous_integral_ofLaw {A : Type*} [TopologicalSpace A] {g : A × ℝ → ℝ} (hg : Continuous g)
    {lam : A → Law} (hlam : Continuous lam) : Continuous fun a => ∫ y, g (a, y) ∂(ofLaw (lam a)) :=
  continuous_integral_onLine hg hlam

/-- Bounds of the integrals of continuous tests give bounds of the measures of all sets. -/
lemma measure_le_add_of_integral_le {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] {Q S : Measure E}
    [IsFiniteMeasure Q] [IsFiniteMeasure S] {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g : E →ᵇ ℝ, (∀ q, 0 ≤ g q) → (∀ q, g q ≤ 1) → ∫ q, g q ∂Q ≤ ∫ q, g q ∂S + ε)
    {T : Set E} (hT : MeasurableSet T) : Q T ≤ S T + ENNReal.ofReal ε := by
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hclosed : ∀ F : Set E, IsClosed F → Q F ≤ S F + ENNReal.ofReal ε := by
    intro F hF
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have h1 := tendsto_integral_thickenedIndicator_of_isClosed Q hF hpos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_integral_thickenedIndicator_of_isClosed S hF hpos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 : Q.real F ≤ S.real F + ε := by
      refine le_of_tendsto_of_tendsto' h1 (h2.add_const ε) fun n => ?_
      set g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun q => (thickenedIndicator (hpos n) F q : ℝ)) (by fun_prop) 1 (fun q => by
          simpa using thickenedIndicator_le_one (hpos n) F q)
      exact h g (fun q => NNReal.coe_nonneg _)
        (fun q => NNReal.coe_le_one.2 (thickenedIndicator_le_one (hpos n) F q))
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := S), ← ENNReal.ofReal_add measureReal_nonneg hε]
    exact ENNReal.ofReal_le_ofReal h3
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨F, hFT, hF, hrF⟩ := hT.exists_lt_isClosed_of_ne_top (measure_ne_top Q T) hr
  exact hrF.trans_le ((hclosed F hF).trans (by gcongr))

/-- **Absolute continuity with respect to the own marginal times the kernel** from bounds against
continuous tests, with finite measures `R` that may be unrelated to the marginal. -/
theorem ac_compProd_of_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [TopologicalSpace (A × B)]
    [TopologicalSpace.PseudoMetrizableSpace (A × B)] [BorelSpace (A × B)]
    {Q : Measure (A × B)} [IsProbabilityMeasure Q] {ℓ : Kernel A B} [IsMarkovKernel ℓ]
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : Measure A, IsFiniteMeasure R ∧ ∀ g : (A × B) →ᵇ ℝ,
      (∀ q, 0 ≤ g q) → (∀ q, g q ≤ 1) → ∫ q, g q ∂Q ≤ ∫ q, g q ∂(R ⊗ₘ ℓ) + ε) :
    Q ≪ (Q.map Prod.fst) ⊗ₘ ℓ := by
  have hQ1 : IsProbabilityMeasure (Q.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨R, hR, hg⟩ := h ε (by exact_mod_cast hε)
  -- a set `D` that is null for the marginal and carries the singular part of `R`
  have hs := Measure.mutuallySingular_singularPart R (Q.map Prod.fst)
  set D := hs.nullSetᶜ with hD
  have hDm : MeasurableSet D := hs.measurableSet_nullSet.compl
  have hD0 : (Q.map Prod.fst) D = 0 := hs.measure_compl_nullSet
  have hRD : R.restrict Dᶜ ≪ Q.map Prod.fst := by
    have h1 : R.restrict Dᶜ = ((Q.map Prod.fst).withDensity (R.rnDeriv (Q.map Prod.fst))).restrict Dᶜ := by
      conv_lhs => rw [R.haveLebesgueDecomposition_add (Q.map Prod.fst)]
      rw [Measure.restrict_add, hD, compl_compl, hs.restrict_nullSet, zero_add]
    rw [h1]
    exact Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  set N' := N ∩ Prod.fst ⁻¹' Dᶜ with hN'
  have hN'm : MeasurableSet N' := hN.inter (measurable_fst hDm.compl)
  have h1 : Q N ≤ Q N' := by
    have h2 : N ⊆ N' ∪ Prod.fst ⁻¹' D := fun q hq => by
      by_cases h : q.1 ∈ D
      · exact Or.inr h
      · exact Or.inl ⟨hq, h⟩
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply measurable_fst hDm, hD0, add_zero]
  have h3 : (R ⊗ₘ ℓ) N' = 0 := by
    have h4 : (R.restrict Dᶜ ⊗ₘ ℓ) N = 0 := hRD.compProd_left ℓ hN0
    rw [Measure.compProd_apply hN, ← lintegral_indicator hDm.compl] at h4
    rw [Measure.compProd_apply hN'm, ← h4]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ Dᶜ
    · rw [indicator_of_mem ha]
      congr 1; ext y; simp only [hN', mem_preimage, mem_inter_iff, ha, and_true]
    · rw [indicator_of_notMem ha, show Prod.mk a ⁻¹' N' = ∅ by
        ext y; simp only [hN', mem_preimage, mem_inter_iff, ha, and_false, mem_empty_iff_false],
        measure_empty]
  have h5 := measure_le_add_of_integral_le (S := R ⊗ₘ ℓ) ε.2 hg hN'm
  rw [h3, zero_add] at h5
  exact h1.trans (h5.trans_eq ENNReal.ofReal_coe_nnreal)

end NormalityBeyondPisot
