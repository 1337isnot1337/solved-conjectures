import Conjectures.NormalityBeyondPisot.BranchMain
import Conjectures.NormalityBeyondPisot.Phase
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits of time averages of laws

Compactness, support, almost everywhere continuous images and invariance of weak limits of the
averages over the times `1, …, N` of the laws of random variables.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

variable {E Ω F G : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {κ : Kernel E Ω} [IsMarkovKernel κ]
  {u : E} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] {V : ℕ → Ω → F}

/-- The average of the laws of `V 1, …, V (N + 1)`. -/
noncomputable def avgLaw (κ : Kernel E Ω) (u : E) (V : ℕ → Ω → F) (N : ℕ) : Measure F :=
  ((N : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), (κ u).map (V (k + 1))

omit [TopologicalSpace F] [BorelSpace F] in
lemma isProbabilityMeasure_avgLaw (hV : ∀ k, Measurable (V k)) (N : ℕ) :
    IsProbabilityMeasure (avgLaw κ u V N) := by
  constructor
  have h : ∀ k, (κ u).map (V k) univ = 1 := fun k => by
    rw [Measure.map_apply (hV k) .univ, preimage_univ, measure_univ]
  rw [avgLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma integral_avgLaw (hV : ∀ k, Measurable (V k)) (N : ℕ) (g : F →ᵇ ℝ) :
    ∫ q, g q ∂(avgLaw κ u V N) = avg κ (N + 1) u fun k ω => g (V k ω) := by
  have hi : ∀ k, IsProbabilityMeasure ((κ u).map (V k)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff (hV k).aemeasurable).2 inferInstance
  rw [avgLaw, integral_smul_measure, integral_finsetSum_measure fun k _ => g.integrable _, avg,
    smul_eq_mul]
  congr 1
  · rw [ENNReal.toReal_inv, ENNReal.toReal_add (by finiteness) (by finiteness)]; simp
  · exact Finset.sum_congr rfl fun k _ =>
      integral_map (hV _).aemeasurable g.continuous.aestronglyMeasurable

/-- The average law as a probability measure. -/
noncomputable def avgProb (κ : Kernel E Ω) [IsMarkovKernel κ] (u : E) (V : ℕ → Ω → F)
    (hV : ∀ k, Measurable (V k)) (N : ℕ) : ProbabilityMeasure F :=
  ⟨avgLaw κ u V N, isProbabilityMeasure_avgLaw hV N⟩

lemma isTimeLimit_iff (hV : ∀ k, Measurable (V k)) {l : Filter ℕ} {Q : ProbabilityMeasure F} :
    IsTimeLimit κ u V (l.map (· + 1)) (Q : Measure F) ↔ Tendsto (avgProb κ u V hV) l (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun g => ?_
  rw [tendsto_map'_iff]
  refine tendsto_congr fun N => ?_
  exact (integral_avgLaw hV N g).symm

/-- A filter of times at infinity is the shift of a filter at infinity. -/
lemma map_pred_succ {l : Filter ℕ} (hl : l ≤ atTop) : (l.map (· - 1)).map (· + 1) = l := by
  rw [Filter.map_map]
  refine (Filter.map_congr ?_).trans Filter.map_id
  filter_upwards [hl (eventually_ge_atTop 1)] with N hN
  simp only [Function.comp_apply, id]; omega

/-- **Compactness.** Along a subsequence of any sequence of times the averaged laws converge. -/
theorem exists_timeLimit [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F] [T2Space F]
    (hV : ∀ k, Measurable (V k)) {K : Set F} (hK : IsCompact K) (hVK : ∀ k, ∀ᵐ ω ∂(κ u), V (k + 1) ω ∈ K)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ Q : Measure F, IsProbabilityMeasure Q ∧ (∀ᵐ q ∂Q, q ∈ K) ∧
        IsTimeLimit κ u V (map (φ ∘ ψ) atTop) Q := by
  have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (E := F)
    (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds (fun _ => hK) (Or.inr monotone_const)
  have hmem : ∀ i, avgProb κ u V hV (φ i - 1) ∈ {μ : ProbabilityMeasure F | ∀ _ : ℕ, μ Kᶜ ≤ 0} := by
    intro i _
    refine le_of_eq ?_
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    change avgLaw κ u V (φ i - 1) Kᶜ = 0
    rw [avgLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [Measure.map_apply (hV _) hK.measurableSet.compl]
    exact hVK k
  obtain ⟨Q, hQ, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨ψ, hψ, Q, inferInstance, ?_, ?_⟩
  · have h1 := hQ 0
    exact (ProbabilityMeasure.null_iff_toMeasure_null _ _).1 (le_antisymm h1 zero_le)
  · have hle : map (φ ∘ ψ) atTop ≤ atTop := hφ.comp hψ.tendsto_atTop
    rw [← map_pred_succ hle, isTimeLimit_iff hV, tendsto_map'_iff, tendsto_map'_iff]
    exact hlim

/-- Almost everywhere continuous images of weak limits of averages. -/
theorem IsTimeLimit.map [HasOuterApproxClosed F] [HasOuterApproxClosed G] (hV : ∀ k, Measurable (V k))
    {l : Filter ℕ} [l.IsCountablyGenerated] (hl : l ≤ atTop) {Q : Measure F} [IsProbabilityMeasure Q]
    (h : IsTimeLimit κ u V l Q) {U : F → G} (hU : Measurable U) (hc : ∀ᵐ q ∂Q, ContinuousAt U q) :
    IsTimeLimit κ u (fun k ω => U (V k ω)) l (Q.map U) := by
  rw [← map_pred_succ hl] at h ⊢
  have h1 := (isTimeLimit_iff (Q := ⟨Q, inferInstance⟩) hV).1 h
  have h2 := tendsto_map_of_ae_continuousAt h1 hU hc
  have hUV : ∀ k, Measurable fun ω => U (V k ω) := fun k => hU.comp (hV k)
  have hQU : IsProbabilityMeasure (Q.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  refine (isTimeLimit_iff (Q := ⟨Q.map U, hQU⟩) hUV).2 (h2.congr fun N => ?_)
  refine Subtype.ext ((ProbabilityMeasure.toMeasure_map (avgProb κ u V hV N)).trans ?_)
  change (avgLaw κ u V N).map U = avgLaw κ u (fun k ω => U (V k ω)) N
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hU hs, avgLaw, avgLaw, Measure.smul_apply, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_apply (hV _) (hU hs), Measure.map_apply (hUV _) hs]; rfl

omit [IsMarkovKernel κ] in
/-- Weak limits are unique. -/
lemma IsTimeLimit.unique [HasOuterApproxClosed F] {l : Filter ℕ} [l.NeBot] {Q Q' : Measure F}
    [IsFiniteMeasure Q] [IsFiniteMeasure Q'] (h : IsTimeLimit κ u V l Q) (h' : IsTimeLimit κ u V l Q') :
    Q = Q' :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => tendsto_nhds_unique (h g) (h' g)

/-- **Invariance of weak limits.** If `V (k + 1) = U (V k)` almost surely and `U` is continuous at
almost every point of the limit, the limit is invariant under `U`. -/
theorem IsTimeLimit.invariant [HasOuterApproxClosed F] (hV : ∀ k, Measurable (V k))
    {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ atTop) {Q : Measure F}
    [IsProbabilityMeasure Q] (h : IsTimeLimit κ u V l Q) {U : F → F} (hU : Measurable U)
    (hc : ∀ᵐ q ∂Q, ContinuousAt U q) (hstep : ∀ k, 1 ≤ k → ∀ᵐ ω ∂(κ u), V (k + 1) ω = U (V k ω)) :
    Q.map U = Q := by
  have hQU : IsProbabilityMeasure (Q.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  have h1 := h.map hV hl hU hc
  refine h1.unique fun g => ?_
  have h2 := (h g).add ((tendsto_avg_shift (u := fun k => ∫ ω, g (V (k + 1) ω) ∂(κ u)) (C := ‖g‖)
    fun k => by
      have := norm_integral_le_of_norm_le_const (μ := κ u) (f := fun ω => g (V (k + 1) ω))
        (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
      simpa using this).mono_left hl)
  rw [add_zero] at h2
  refine h2.congr fun N => ?_
  rw [avg, add_sub_cancel, avg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  filter_upwards [hstep (k + 1) (by omega)] with ω hω
  rw [hω]

/-- A sequence of real numbers converges if every subsequence has a further subsequence with the
given limit. -/
lemma tendsto_of_subsequences {v : ℕ → ℝ} {c : ℝ} (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto v (map (φ ∘ ψ) atTop) (𝓝 c)) : Tendsto v atTop (𝓝 c) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  exact ⟨ψ, tendsto_map'_iff.1 hψ⟩

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The compact set that contains the observed quadruples. -/
def obsBox (a b : ℝ) : Set (ℝ × Law × ℝ × ℝ) :=
  Icc 0 (Real.logb b a + 1) ×ˢ (univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1))

lemma isCompact_obsBox (a b : ℝ) : IsCompact (obsBox a b) :=
  isCompact_Icc.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma observe_mem (k : ℕ) (hk : 1 ≤ k) (ω : Ω) : observe a b f c h x lam k ω ∈ obsBox a b := by
  have h1 := iterate_mem_unit (b := b) hk (f (x ω))
  have h2 := H.mem_y ω
  exact ⟨H.phase_mem k ω, mem_univ _, ⟨h1.1, h1.2.le⟩, iterate_greedy_mem a ⟨h2.1, h2.2.le⟩ _⟩

/-- For almost every `x` the conditional law given `x` is carried by the fibre. -/
lemma ae_fibre [IsProbabilityMeasure P] [IsMarkovKernel κ] :
    ∀ᵐ u ∂(P.map x), ∀ᵐ ω ∂(κ u), x ω = u := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q : ℝ × Ω => x q.2 = q.1) ?_
  rw [H.disint]
  refine (ae_map_iff (H.measurable_x.prodMk measurable_id).aemeasurable ?_).2
    (Eventually.of_forall fun ω => rfl)
  exact measurableSet_eq_fun (H.measurable_x.comp measurable_snd) measurable_fst

/-- **Equidistribution from the joint limits.** If the third marginal of every joint limit is `m`,
the orbit of `f u` equidistributes for `m`. -/
theorem equidistributes_of_limits [IsMarkovKernel κ] {u : ℝ} (hu : ∀ᵐ ω ∂(κ u), x ω = u)
    {m : Measure ℝ} (hlim : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ Q : Measure (ℝ × Law × ℝ × ℝ),
      IsProbabilityMeasure Q → (∀ᵐ q ∂Q, q ∈ obsBox a b) →
      IsTimeLimit κ u (observe a b f c h x lam) (map φ atTop) Q → Q.map (fun q => q.2.2.1) = m) :
    Equidistributes (fun k => (greedy b)^[k] (f u)) m := by
  intro g
  have e : PisotRajchmanNormality.avg (fun n => g ((greedy b)^[n] (f u)))
      = fun N => avg κ N u fun k ω => g (observe a b f c h x lam k ω).2.2.1 := by
    ext N
    rw [PisotRajchmanNormality.avg, avg, smul_eq_mul, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k =>
      ∫ ω, g (observe a b f c h x lam k ω).2.2.1 ∂(κ u)) 0 N 1]
    congr 1
    refine Finset.sum_congr (by ext k; simp) fun k _ => ?_
    have h1 : (fun ω => g (observe a b f c h x lam k ω).2.2.1) =ᵐ[κ u]
        fun _ => g ((greedy b)^[k] (f u)) := by
      filter_upwards [hu] with ω hω
      simp only [observe, hω]
    rw [integral_congr_ae h1]; simp
  rw [e]
  refine tendsto_of_subsequences fun φ hφ => ?_
  obtain ⟨ψ, hψ, Q, hQ, hQK, hQl⟩ := exists_timeLimit (κ := κ) (u := u) H.measurable_observe
    (isCompact_obsBox a b) (fun k => Eventually.of_forall (H.observe_mem (k + 1) (by omega))) hφ
  refine ⟨ψ, hψ, ?_⟩
  have h1 := hlim (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) Q hQ hQK hQl
  have hc : Continuous fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  rw [← h1, integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact hQl (g.compContinuous ⟨_, hc⟩)

end Sampling

end NormalityBeyondPisot
