import Conjectures.NormalityBeyondPisot.Entropy
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Resampling from a kernel

A point `y` is drawn from `K (T ω)`, independently of everything else given `T ω`. We compute
conditional probabilities given the first coordinate and bound the information that the first
coordinate carries about a cell of `y`, when `K (T ω)` is absolutely continuous with respect to a
probability `ℓ (T ω)`.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal

namespace NormalityBeyondPisot

variable {Ω τ : Type*} {𝓛 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : Ω → τ} (hT : Measurable T) (K : Kernel τ ℝ) [IsMarkovKernel K]

/-- The law of `(ω, y)` where `y` is drawn from `K (T ω)`. -/
noncomputable def resample (P : Measure Ω) {T : Ω → τ} (hT : Measurable T) (K : Kernel τ ℝ) :
    Measure (Ω × ℝ) := P ⊗ₘ (K.comap T hT)

instance (hT : Measurable T) : IsProbabilityMeasure (resample P hT K) := by
  unfold resample; infer_instance

lemma measurePreserving_fst_resample : MeasurePreserving Prod.fst (resample P hT K) P :=
  ⟨measurable_fst, by rw [resample]; exact Measure.fst_compProd _ _⟩

/-- The new point has the conditional law of the old one. -/
lemma map_resample {Y : Ω → ℝ} (hK : P.map T ⊗ₘ K = P.map fun ω => (T ω, Y ω)) :
    MeasurePreserving (fun x : Ω × ℝ => (T x.1, x.2)) (resample P hT K)
      (P.map fun ω => (T ω, Y ω)) := by
  have hS : Measurable fun x : Ω × ℝ => (T x.1, x.2) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  refine ⟨hS, ?_⟩
  rw [← hK]
  ext s hs
  rw [Measure.map_apply hS hs, resample, Measure.compProd_apply (hS hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hT]
  rfl

/-- The σ-algebra of the first coordinate. -/
abbrev fstσ (Ω : Type*) [mΩ : MeasurableSpace Ω] : MeasurableSpace (Ω × ℝ) :=
  mΩ.comap Prod.fst

lemma fstσ_le : fstσ Ω ≤ (Prod.instMeasurableSpace : MeasurableSpace (Ω × ℝ)) := measurable_fst.comap_le

include hT in
omit [IsMarkovKernel K] in
lemma measurable_kernel_section [IsSFiniteKernel K] {E : Set (Ω × ℝ)} (hE : MeasurableSet E) :
    Measurable fun ω => (K (T ω)).real {y | (ω, y) ∈ E} :=
  (Kernel.measurable_kernel_prodMk_left (κ := K.comap T hT) hE).ennreal_toReal

/-- The conditional probability given the first coordinate. -/
lemma cp_resample {E : Set (Ω × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂(resample P hT K), cp (resample P hT K) (fstσ Ω) E x
      = (K (T x.1)).real {y | (x.1, y) ∈ E} := by
  have hg := measurable_kernel_section hT K hE
  have hgi : Integrable (fun x : Ω × ℝ => (K (T x.1)).real {y | (x.1, y) ∈ E}) (resample P hT K) :=
    Integrable.of_bound (hg.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq fstσ_le (integrable_ind hE)
    (fun s _ _ => hgi.integrableOn) ?_ ?_).symm
  · rintro s ⟨B, hB, rfl⟩ -
    have h1 : ∫ x in Prod.fst ⁻¹' B, (K (T x.1)).real {y | (x.1, y) ∈ E} ∂(resample P hT K)
        = ∫ ω in B, (K (T ω)).real {y | (ω, y) ∈ E} ∂P := by
        conv_rhs => rw [← (measurePreserving_fst_resample (P := P) hT K).map_eq]
        exact (setIntegral_map hB hg.aestronglyMeasurable measurable_fst.aemeasurable).symm
    rw [h1, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hE, measureReal_def, resample,
      Measure.compProd_apply (hE.inter (measurable_fst hB)), integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => measureReal_nonneg) hg.aestronglyMeasurable,
      ← lintegral_indicator hB]
    congr 1
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h, ofReal_measureReal]
      simp only [Kernel.comap_apply]
      congr 1; ext y; simp [h]
    · rw [indicator_of_notMem h]
      have : Prod.mk ω ⁻¹' (E ∩ Prod.fst ⁻¹' B) = ∅ := by ext y; simp [h]
      rw [this, measure_empty]
  · exact (hg.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- The density of `K a` with respect to `ℓ a`. -/
noncomputable def dens {τ : Type*} [MeasurableSpace τ] (K ℓ : Kernel τ ℝ) (a : τ) (y : ℝ) : ℝ≥0∞ :=
  Kernel.rnDeriv K ℓ a y

omit [IsMarkovKernel K] in
lemma measurable_dens (ℓ : Kernel τ ℝ) [IsFiniteKernel K] [IsFiniteKernel ℓ] :
    Measurable fun x : τ × ℝ => dens K ℓ x.1 x.2 := Kernel.measurable_rnDeriv K ℓ

include hT in
omit [IsMarkovKernel K] in
lemma measurableSet_dens (ℓ : Kernel τ ℝ) [IsFiniteKernel K] [IsFiniteKernel ℓ] (M : ℕ) :
    MeasurableSet {x : Ω × ℝ | (M : ℝ≥0∞) < dens K ℓ (T x.1) x.2} :=
  measurableSet_lt measurable_const
    ((measurable_dens K ℓ).comp ((hT.comp measurable_fst).prodMk measurable_snd))

/-- Where the density is at most `M` the kernel is at most `M` times the reference. -/
lemma kernel_le {ℓ : Kernel τ ℝ} [IsMarkovKernel ℓ] {a : τ} (h : K a ≪ ℓ a) {M : ℕ} {E : Set ℝ}
    (hM : ∀ y ∈ E, dens K ℓ a y ≤ M) :
    (K a).real E ≤ M * (ℓ a).real E := by
  have h1 : K a E ≤ M * ℓ a E := by
    rw [← Measure.setLIntegral_rnDeriv h E]
    calc ∫⁻ y in E, (K a).rnDeriv (ℓ a) y ∂(ℓ a) = ∫⁻ y in E, dens K ℓ a y ∂(ℓ a) :=
          lintegral_congr_ae (ae_restrict_of_ae Kernel.rnDeriv_eq_rnDeriv_measure.symm)
      _ ≤ ∫⁻ _ in E, (M : ℝ≥0∞) ∂(ℓ a) := setLIntegral_mono measurable_const hM
      _ = M * ℓ a E := setLIntegral_const _ _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) h1
  simpa [measureReal_def, ENNReal.toReal_mul] using this

/-- Large values of the density are unlikely. -/
lemma exists_dens_le {ℓ : Kernel τ ℝ} [IsMarkovKernel ℓ] (h : ∀ᵐ ω ∂P, K (T ω) ≪ ℓ (T ω)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ (resample P hT K).real {x | (M : ℝ≥0∞) < dens K ℓ (T x.1) x.2} ≤ ε := by
  set E : ℕ → Set (Ω × ℝ) := fun M => {x | (M : ℝ≥0∞) < dens K ℓ (T x.1) x.2} with hE
  have hEm : ∀ M, MeasurableSet (E M) := measurableSet_dens hT K ℓ
  have hanti : Antitone E := fun M N hMN x hx =>
    lt_of_le_of_lt (by exact_mod_cast hMN : (M : ℝ≥0∞) ≤ N) hx
  have h0 : resample P hT K (⋂ M, E M) = 0 := by
    have hm := MeasurableSet.iInter hEm
    rw [resample, Measure.compProd_apply hm, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hm)]
    filter_upwards [h] with ω hω
    refine hω ?_
    have := Kernel.rnDeriv_lt_top K ℓ (a := T ω)
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 this)
    intro hlt
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
    exact absurd (mem_iInter.1 hy M) (not_lt.2 hM.le)
  have h1 := tendsto_measure_iInter_atTop (μ := resample P hT K)
    (fun M => (hEm M).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨M, hM1, hM2⟩ := ((h2.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨M, hM2, (show (resample P hT K).real (E M) < ε from hM1).le⟩

lemma split_mul_log_le {k a b q M N : ℝ} (hk : k = a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hM : 0 < M) (hN : 0 < N) (hq : 1 / (2 * N) ≤ q) (haq : a ≤ 2 * M * q) :
    k * -log q - negMulLog k ≤ a * log (4 * M) + b * log (4 * N) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h1 : negMulLog a + negMulLog b ≤ negMulLog k + k * log 2 := by
    have := concaveOn_negMulLog.2 (show a ∈ Ici (0 : ℝ) from ha) (show b ∈ Ici (0 : ℝ) from hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * a + 1 / 2 * b = 1 / 2 * k by rw [hk]; ring, negMulLog_mul] at this
    have h2 : negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 := by
      rw [negMulLog, one_div, Real.log_inv]; ring
    rw [h2] at this
    linarith
  have h2 : -a * log a ≥ -a * log (2 * M * q) := by
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [Real.log_le_log h haq]
  have h3 : 0 ≤ negMulLog b := Real.negMulLog_nonneg hb hb1
  have h4 : -log q ≤ log (2 * N) := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 hq0) ?_
    rw [inv_le_comm₀ hq0 (by positivity), ← one_div]; exact hq
  have h5 : log (2 * M * q) = log (2 * M) + log q := Real.log_mul (by positivity) hq0.ne'
  have h6 : log (4 * M) = log (2 * M) + log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have h7 : log (4 * N) = log (2 * N) + log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have h8 := mul_le_mul_of_nonneg_left h4 hb
  rw [h5] at h2
  rw [h6, h7, hk]
  rw [hk] at h1
  unfold negMulLog at *
  linarith

/-- Gibbs' inequality. -/
lemma gibbs {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i ≤ 1) :
    ∑ i, negMulLog (p i) ≤ ∑ i, -log (q i) * p i := by
  have h : ∀ i, negMulLog (p i) - -log (q i) * p i ≤ q i - p i := fun i => by
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]; simp [(hq i).le]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) h)
      rw [Real.log_div (hq i).ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h2
      rw [negMulLog]; linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h2
  linarith

/-- The first coordinate carries little more information about a cell of the new point than the
reference kernel does. -/
theorem entropy_resample_le {ℓ : Kernel τ ℝ} [IsMarkovKernel ℓ] (h : ∀ᵐ ω ∂P, K (T ω) ≪ ℓ (T ω))
    (h𝓛 : 𝓛 ≤ mΩ)
    (hℓ : ∀ s, MeasurableSet s → Measurable[𝓛] fun ω => (ℓ (T ω)).real s)
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {W : ℝ → ι} (hW : Measurable W) {M : ℕ} (hM : 1 ≤ M) :
    H (resample P hT K) (𝓛.comap Prod.fst) (fun x => W x.2)
      ≤ H (resample P hT K) (fstσ Ω) (fun x => W x.2) + log (4 * M)
        + (resample P hT K).real {x | (M : ℝ≥0∞) < dens K ℓ (T x.1) x.2}
          * log (4 * Fintype.card ι) := by
  classical
  set P' := resample P hT K with hP'
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hle : 𝓛.comap Prod.fst ≤ fstσ Ω := MeasurableSpace.comap_mono h𝓛
  have hle' : 𝓛.comap Prod.fst ≤ (Prod.instMeasurableSpace : MeasurableSpace (Ω × ℝ)) := hle.trans fstσ_le
  have hV : Measurable fun x : Ω × ℝ => W x.2 := hW.comp measurable_snd
  have hWm : ∀ i, MeasurableSet (W ⁻¹' {i}) := fun i => hW (measurableSet_singleton i)
  have hVm : ∀ i, MeasurableSet ((fun x : Ω × ℝ => W x.2) ⁻¹' {i}) :=
    fun i => hV (measurableSet_singleton i)
  set q : ι → Ω × ℝ → ℝ := fun i x => ((ℓ (T x.1)).real (W ⁻¹' {i}) + 1 / N) / 2 with hq
  have hqm : ∀ i, Measurable[𝓛.comap Prod.fst] (q i) := fun i =>
    (((hℓ _ (hWm i)).comp (comap_measurable _)).add_const _).div_const _
  have hq0 : ∀ i x, 1 / (2 * N) ≤ q i x := fun i x => by
    have := measureReal_nonneg (μ := ℓ (T x.1)) (s := W ⁻¹' {i})
    simp only [hq]
    rw [show 1 / (2 * N) = (0 + 1 / N) / 2 by field_simp; ring]
    gcongr
  have hqpos : ∀ i x, 0 < q i x := fun i x => lt_of_lt_of_le (by positivity) (hq0 i x)
  have hsum : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ∀ E, MeasurableSet E →
      ∑ i, ν.real (W ⁻¹' {i} ∩ E) = ν.real E := fun ν _ E hE => by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => ?_) fun i _ => (hWm i).inter hE]
    · congr 1; ext y; simp
    · refine Disjoint.mono inter_subset_left inter_subset_left ?_
      exact Disjoint.preimage _ (disjoint_singleton.2 hij)
  have hq1 : ∀ x, ∑ i, q i x = 1 := fun x => by
    have h1 := hsum (ℓ (T x.1)) inferInstance univ MeasurableSet.univ
    simp only [inter_univ, probReal_univ] at h1
    simp only [hq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hN]
    field_simp; norm_num
  have hqle : ∀ i x, q i x ≤ 1 := fun i x => by
    rw [← hq1 x]
    exact Finset.single_le_sum (f := fun i => q i x) (fun j _ => (hqpos j x).le) (Finset.mem_univ i)
  have hφm : ∀ i, StronglyMeasurable[𝓛.comap Prod.fst] fun x => -log (q i x) := fun i =>
    (Real.measurable_log.comp (hqm i)).neg.stronglyMeasurable
  have hφi : ∀ i, Integrable (fun x => -log (q i x)) P' := fun i => by
    refine Integrable.of_bound ((hφm i).mono hle').aestronglyMeasurable (log (2 * N))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (neg_nonneg.2 (Real.log_nonpos (hqpos i x).le (hqle i x))),
      ← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 (hqpos i x)) ?_
    rw [inv_le_comm₀ (hqpos i x) (by positivity), ← one_div]; exact hq0 i x
  have hφc : ∀ {m₂ : MeasurableSpace (Ω × ℝ)}, m₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Ω × ℝ)) →
      ∀ i, Integrable (fun x => -log (q i x) * cp P' m₂ ((fun x => W x.2) ⁻¹' {i}) x) P' := by
    intro m₂ h₂ i
    refine (hφi i).mul_bdd (c := 1) (measurable_cp h₂).aestronglyMeasurable ?_
    filter_upwards [cp_nonneg (P := P') (m := m₂) (E := (fun x => W x.2) ⁻¹' {i}),
      cp_le_one (P := P') h₂ (hVm i)] with x h1 h2
    rwa [Real.norm_of_nonneg h1]
  have hstep1 : H P' (𝓛.comap Prod.fst) (fun x => W x.2)
      ≤ ∫ x, ∑ i, -log (q i x) * cp P' (fstσ Ω) ((fun x => W x.2) ⁻¹' {i}) x ∂P' := by
    have e : ∫ x, ∑ i, -log (q i x) * cp P' (fstσ Ω) ((fun x => W x.2) ⁻¹' {i}) x ∂P'
        = ∫ x, ∑ i, -log (q i x) * cp P' (𝓛.comap Prod.fst) ((fun x => W x.2) ⁻¹' {i}) x ∂P' := by
      rw [integral_finsetSum _ fun i _ => hφc fstσ_le i, integral_finsetSum _ fun i _ => hφc hle' i]
      exact Finset.sum_congr rfl fun i _ => integral_mul_cp_le hle fstσ_le (hVm i) (hφm i) (hφi i)
    rw [e]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_term hle' hV i)
      (integrable_finsetSum _ fun i _ => hφc hle' i) ?_
    filter_upwards [cp_prob (P := P') hle' hV] with x hx
    exact gibbs hx.1 hx.2.2 (fun i => hqpos i x) (hq1 x).le
  set D : Set (Ω × ℝ) := {x | (M : ℝ≥0∞) < dens K ℓ (T x.1) x.2} with hD
  have hDm : MeasurableSet D := measurableSet_dens hT K ℓ M
  have hstep2 : ∫ x, ∑ i, -log (q i x) * cp P' (fstσ Ω) ((fun x => W x.2) ⁻¹' {i}) x ∂P'
      - H P' (fstσ Ω) (fun x => W x.2)
      ≤ ∫ x, (log (4 * M) + cp P' (fstσ Ω) D x * log (4 * N)) ∂P' := by
    have i1 := integrable_finsetSum (μ := P') Finset.univ fun i _ => hφc fstσ_le i
    have i2 := integrable_finsetSum (μ := P') Finset.univ
      fun i _ => integrable_term (P := P') fstσ_le hV i
    rw [H, ← integral_sub i1 i2]
    refine integral_mono_ae (i1.sub i2) ((integrable_const _).add (integrable_cp.mul_const _)) ?_
    have hac : ∀ᵐ x ∂P', K (T x.1) ≪ ℓ (T x.1) :=
      (measurePreserving_fst_resample hT K).quasiMeasurePreserving.ae h
    filter_upwards [hac, cp_resample hT K hDm, ae_all_iff.2 fun i => cp_resample hT K (hVm i)]
      with x h1 h2 h3
    simp only [← hP'] at h2 h3
    simp only [h2, h3]
    set D' : Set ℝ := {y | (x.1, y) ∈ D} with hD'
    have hD'm : MeasurableSet D' := measurable_prodMk_left hDm
    have hk : ∀ i, (K (T x.1)).real {y | (x.1, y) ∈ (fun x : Ω × ℝ => W x.2) ⁻¹' {i}}
        = (K (T x.1)).real (W ⁻¹' {i} ∩ D'ᶜ) + (K (T x.1)).real (W ⁻¹' {i} ∩ D') := fun i => by
      rw [add_comm]; exact (measureReal_inter_add_sdiff hD'm).symm
    have hterm : ∀ i, -log (q i x) * (K (T x.1)).real {y | (x.1, y) ∈ (fun x : Ω × ℝ => W x.2) ⁻¹' {i}}
        - negMulLog ((K (T x.1)).real {y | (x.1, y) ∈ (fun x : Ω × ℝ => W x.2) ⁻¹' {i}})
        ≤ (K (T x.1)).real (W ⁻¹' {i} ∩ D'ᶜ) * log (4 * M)
          + (K (T x.1)).real (W ⁻¹' {i} ∩ D') * log (4 * N) := fun i => by
      rw [mul_comm]
      refine split_mul_log_le (hk i) measureReal_nonneg measureReal_nonneg measureReal_le_one
        (by linarith) hN0 (hq0 i x) ?_
      have h4 := kernel_le K h1 (M := M) (E := W ⁻¹' {i} ∩ D'ᶜ) fun y hy => not_lt.1 hy.2
      have h5 : (ℓ (T x.1)).real (W ⁻¹' {i} ∩ D'ᶜ) ≤ (ℓ (T x.1)).real (W ⁻¹' {i}) :=
        measureReal_mono inter_subset_left
      have h6 : (ℓ (T x.1)).real (W ⁻¹' {i}) ≤ 2 * q i x := by
        simp only [hq]; have : 0 < 1 / N := by positivity
        linarith
      nlinarith
    have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hsum _ inferInstance _ hD'm.compl, hsum _ inferInstance _ hD'm] at h7
    have h8 : (K (T x.1)).real D'ᶜ * log (4 * M) ≤ 1 * log (4 * M) :=
      mul_le_mul_of_nonneg_right measureReal_le_one (Real.log_nonneg (by linarith))
    linarith
  rw [integral_add (integrable_const _) (integrable_cp.mul_const _), integral_mul_const,
    integral_cp fstσ_le hDm] at hstep2
  simp only [integral_const, probReal_univ, one_smul] at hstep2
  linarith

end NormalityBeyondPisot
