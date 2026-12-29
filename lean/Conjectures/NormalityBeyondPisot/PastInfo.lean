import Conjectures.NormalityBeyondPisot.StationaryInfo
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Conditional probabilities of words given the past

For a base σ-algebra `𝓛` with `S⁻¹ 𝓛 = 𝓛 ∨ σ(D)` the conditional probability of the observed word
of length `m` is a product along the orbit. If `S` is ergodic and `D` has positive entropy given
`𝓛`, it decays exponentially.
-/

open MeasureTheory Filter Topology Set Real Asymptotics

namespace NormalityBeyondPisot

variable {Ω : Type*} {𝓛 mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι κ : Type*} [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] {S : Ω → Ω} {D : Ω → ι}

/-- The conditional probability of the observed value of `W`. -/
noncomputable def obsProb (P : Measure Ω) (𝓛 : MeasurableSpace Ω) (W : Ω → ι) (ω : Ω) : ℝ :=
  cp P 𝓛 (W ⁻¹' {W ω}) ω

lemma measurable_obsProb (h𝓛 : 𝓛 ≤ mΩ) {W : Ω → ι} (hW : Measurable W) : Measurable (obsProb P 𝓛 W) := by
  classical
  have e : obsProb P 𝓛 W = fun ω => ∑ i, (W ⁻¹' {i}).indicator (cp P 𝓛 (W ⁻¹' {i})) ω := by
    ext ω
    rw [Finset.sum_eq_single (W ω)]
    · exact (indicator_of_mem (s := W ⁻¹' {W ω}) rfl _).symm
    · exact fun i _ hi => indicator_of_notMem (fun h => hi h.symm) _
    · simp
  rw [e]
  exact Finset.measurable_sum _ fun i _ => (measurable_cp h𝓛).indicator (hW (measurableSet_singleton i))

lemma obsProb_mem [IsProbabilityMeasure P] (h𝓛 : 𝓛 ≤ mΩ) {W : Ω → ι} (hW : Measurable W) :
    ∀ᵐ ω ∂P, 0 < obsProb P 𝓛 W ω ∧ obsProb P 𝓛 W ω ≤ 1 := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, W ω = i → 0 < cp P 𝓛 (W ⁻¹' {i}) ω := fun i => by
    set A := {ω | cp P 𝓛 (W ⁻¹' {i}) ω ≤ 0} with hA
    have hAm : MeasurableSet[𝓛] A := stronglyMeasurable_cp.measurable measurableSet_Iic
    have hEm := hW (measurableSet_singleton i)
    have h2 := integral_mul_cp (P := P) h𝓛 hEm (φ := A.indicator fun _ => (1 : ℝ))
      (stronglyMeasurable_const.indicator hAm) ((integrable_const _).indicator (h𝓛 _ hAm))
    have h3 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * cp P 𝓛 (W ⁻¹' {i}) ω ∂P ≤ 0 := by
      refine integral_nonpos fun ω => ?_
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h, one_mul]; exact h
      · rw [indicator_of_notMem h, zero_mul]; exact le_rfl
    have h4 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω ∂P
        = P.real (A ∩ W ⁻¹' {i}) := by
      rw [← integral_ind ((h𝓛 _ hAm).inter hEm)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change A.indicator (fun _ => (1 : ℝ)) ω * _ = (A ∩ W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω
      rw [inter_indicator_mul (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ω |>.symm]
      simp only [mul_one]
    have h5 : P.real (A ∩ W ⁻¹' {i}) = 0 := le_antisymm (by linarith) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at h5
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω h hω
    by_contra h6
    exact h ⟨not_lt.1 h6, hω⟩
  filter_upwards [ae_all_iff.2 h1, cp_prob (P := P) h𝓛 hW] with ω h h'
  exact ⟨h _ rfl, h'.2.1 _⟩

variable [IsProbabilityMeasure P]

omit [Fintype ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure P] mΩ in
lemma comap_iterate_eq (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) (j : ℕ) :
    𝓛.comap S^[j] = 𝓛 ⊔ MeasurableSpace.comap (block S D j) inferInstance := by
  refine le_antisymm (comap_iterate_le hL.le j) (sup_le ?_ ?_)
  · induction j with
    | zero => rw [Function.iterate_zero, MeasurableSpace.comap_id]
    | succ j ih =>
      rw [Function.iterate_succ, ← MeasurableSpace.comap_comp]
      exact (le_sup_left.trans hL.ge).trans (MeasurableSpace.comap_mono ih)
  · have h1 : ∀ i < j, MeasurableSpace.comap (fun ω => D (S^[i] ω)) ‹_› ≤ 𝓛.comap S^[j] := by
      intro i hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
      have h2 : 𝓛 ≤ 𝓛.comap S^[d] := by
        clear hi
        induction d with
        | zero => rw [Function.iterate_zero, MeasurableSpace.comap_id]
        | succ d ih =>
          rw [Function.iterate_succ, ← MeasurableSpace.comap_comp]
          exact (le_sup_left.trans hL.ge).trans (MeasurableSpace.comap_mono ih)
      have h3 : MeasurableSpace.comap D ‹_› ≤ 𝓛.comap S^[d + 1] := by
        rw [Function.iterate_succ, ← MeasurableSpace.comap_comp]
        exact (le_sup_right.trans hL.ge).trans (MeasurableSpace.comap_mono h2)
      have h4 := MeasurableSpace.comap_mono (g := S^[i]) h3
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, ← Function.iterate_add] at h4
      rw [show i + d + 1 = d + 1 + i by ring]
      exact h4
    have h5 : Measurable[𝓛.comap S^[j]] (block S D j) :=
      @measurable_pi_iff _ _ _ (𝓛.comap S^[j]) _ _ |>.2 fun i =>
        measurable_iff_comap_le.2 (h1 i i.2)
    exact h5.comap_le

/-- The entropy of a word given the past is additive. -/
lemma H_block_past (hS : MeasurePreserving S P P) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ)
    (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) (m : ℕ) :
    H P 𝓛 (block S D m) = m * H P 𝓛 D := by
  rw [H_block hS.measurable hD h𝓛 m, Finset.sum_congr rfl (g := fun _ => H P 𝓛 D) fun j _ => ?_]
  · simp
  · rw [← comap_iterate_eq hL j]
    exact H_comap (hS.iterate j) h𝓛 hD

/-- The conditional probability of a word is multiplicative along the orbit. -/
lemma obsProb_succ (hS : MeasurePreserving S P P) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ)
    (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) (m : ℕ) : ∀ᵐ ω ∂P,
    obsProb P 𝓛 (block S D (m + 1)) ω = obsProb P 𝓛 D ω * obsProb P 𝓛 (block S D m) (S ω) := by
  have hB := measurable_block hS.measurable hD m
  have hV : Measurable fun ω => block S D m (S ω) := hB.comp hS.measurable
  have h1 := ae_all_iff.2 fun j => cp_sup (P := P) h𝓛 hD hV j
  have h2 := ae_all_iff.2 fun j : Fin m → ι =>
    cp_comap (P' := P) hS h𝓛 (hB (measurableSet_singleton j))
  filter_upwards [h1, h2, obsProb_mem (P := P) h𝓛 hD] with ω h1 h2 h3
  have h4 := h1 (block S D m (S ω))
  have h5 := h2 (block S D m (S ω))
  rw [hL] at h5
  have e1 : (fun ω => block S D m (S ω)) ⁻¹' {block S D m (S ω)}
      = S ⁻¹' (block S D m ⁻¹' {block S D m (S ω)}) := rfl
  rw [e1, h5] at h4
  have e2 : (fun ω => (D ω, block S D m (S ω))) ⁻¹' {(D ω, block S D m (S ω))}
      = block S D (m + 1) ⁻¹' {block S D (m + 1) ω} := by
    ext ω'
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h'⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h
      · have := congrFun h' i
        simpa only [block, Fin.val_succ, Function.iterate_succ_apply] using this
    · intro h
      refine ⟨congrFun h 0, funext fun i => ?_⟩
      have := congrFun h i.succ
      simpa only [block, Fin.val_succ, Function.iterate_succ_apply] using this
  rw [e2] at h4
  have h6 : cp P 𝓛 (D ⁻¹' {D ω}) ω ≠ 0 := h3.1.ne'
  rw [eq_div_iff h6] at h4
  rw [obsProb, ← h4, mul_comm]; rfl

lemma obsProb_block (hS : MeasurePreserving S P P) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ)
    (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) : ∀ᵐ ω ∂P, ∀ m : ℕ,
    obsProb P 𝓛 (block S D m) ω = ∏ j ∈ Finset.range m, obsProb P 𝓛 D (S^[j] ω) := by
  refine ae_all_iff.2 fun m => ?_
  induction m with
  | zero =>
    refine Eventually.of_forall fun ω => ?_
    have : block S D 0 ⁻¹' {block S D 0 ω} = univ := by
      ext ω'; simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [obsProb, this, cp_univ h𝓛]; simp
  | succ m ih =>
    filter_upwards [obsProb_succ hS hD h𝓛 hL m, hS.quasiMeasurePreserving.ae ih] with ω h1 h2
    rw [h1, h2, Finset.prod_range_succ', mul_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]

/-- Zero entropy when the observed value is certain. -/
lemma H_eq_zero_of_obsProb (h𝓛 : 𝓛 ≤ mΩ) (hD : Measurable D) (h : ∀ᵐ ω ∂P, obsProb P 𝓛 D ω = 1) :
    H P 𝓛 D = 0 := by
  rw [H_eq_sum h𝓛 hD]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hE := hD (measurableSet_singleton i)
  set q := cp P 𝓛 (D ⁻¹' {i}) with hq
  have hb : ∀ᵐ ω ∂P, 0 ≤ q ω ∧ q ω ≤ 1 := (cp_prob (P := P) h𝓛 hD).mono fun ω h => ⟨h.1 i, h.2.1 i⟩
  have hqm : Measurable q := measurable_cp h𝓛
  have hi : Integrable (fun ω => 1 - q ω) P := (integrable_const _).sub integrable_cp
  have h1 := integral_mul_cp (P := P) h𝓛 hE (φ := fun ω => 1 - q ω)
    (stronglyMeasurable_const.sub stronglyMeasurable_cp) hi
  have h2 : ∫ ω, (1 - q ω) * (D ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with ω h
    by_cases hω : ω ∈ D ⁻¹' {i}
    · have hω' : D ω = i := hω
      have : q ω = 1 := by rw [← h, obsProb, hω']
      simp [this]
    · rw [indicator_of_notMem hω, mul_zero]; rfl
  rw [h2] at h1
  have hnn : 0 ≤ᵐ[P] fun ω => (1 - q ω) * q ω := hb.mono fun ω h =>
    mul_nonneg (by linarith [h.2]) h.1
  have hint : Integrable (fun ω => (1 - q ω) * q ω) P := by
    refine Integrable.of_bound ((measurable_const.sub hqm).mul hqm).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [h.2]) h.1)]
    nlinarith [h.1, h.2]
  have h3 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h1
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h3] with ω h
  rcases mul_eq_zero.1 h with h | h
  · have : q ω = 1 := by linarith
    change negMulLog (q ω) = 0
    rw [this, negMulLog_one]
  · change negMulLog (q ω) = 0
    rw [h, negMulLog_zero]

/-- **Exponential decay of the conditional probabilities of words.** -/
theorem exists_decay (hS : Ergodic S P) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ)
    (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) (hpos : 0 < H P 𝓛 D) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, obsProb P 𝓛 (block S D m) ω ≤ exp (-(η * m)) := by
  set F : Ω → ℝ := fun ω => min (-log (obsProb P 𝓛 D ω)) 1 with hF
  have hmem := obsProb_mem (P := P) h𝓛 hD
  have hF01 : ∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1 := hmem.mono fun ω h =>
    ⟨le_min (neg_nonneg.2 (log_nonpos h.1.le h.2)) zero_le_one, min_le_right _ _⟩
  have hFm : Measurable F := ((measurable_log.comp (measurable_obsProb h𝓛 hD)).neg).min measurable_const
  have hFi : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable 1 (hF01.mono fun ω h => by
    rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hc : 0 < ∫ ω, F ω ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hF01.mono fun ω h => h.1)) fun h0 => hpos.ne' ?_
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (hF01.mono fun ω h => h.1) hFi).1 h0.symm
    refine H_eq_zero_of_obsProb h𝓛 hD ?_
    filter_upwards [h1, hmem] with ω h h'
    have h2 : min (-log (obsProb P 𝓛 D ω)) 1 = 0 := h
    have h3 : -log (obsProb P 𝓛 D ω) = 0 := by
      rcases min_choice (-log (obsProb P 𝓛 D ω)) 1 with h4 | h4
      · rw [← h4, h2]
      · rw [h4] at h2; norm_num at h2
    exact eq_one_of_pos_of_log_eq_zero h'.1 (by linarith)
  refine ⟨(∫ ω, F ω ∂P) / 2, by positivity, ?_⟩
  have hbirk := AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic hS hFi
  have hall : ∀ᵐ ω ∂P, ∀ j, 0 < obsProb P 𝓛 D (S^[j] ω) :=
    ae_all_iff.2 fun j => (hS.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae
      (hmem.mono fun ω h => h.1)
  filter_upwards [hbirk, hall, obsProb_block hS.toMeasurePreserving hD h𝓛 hL] with ω h1 h2 h3
  filter_upwards [h1.eventually (lt_mem_nhds (by linarith : (∫ ω, F ω ∂P) / 2 < ∫ ω, F ω ∂P)),
    eventually_gt_atTop 0] with m h4 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hm0] at h4
  rw [h3 m, ← log_le_iff_le_exp (Finset.prod_pos fun j _ => h2 j), log_prod fun j _ => (h2 j).ne']
  have h5 : ∑ j ∈ Finset.range m, F (S^[j] ω) ≤ -∑ j ∈ Finset.range m, log (obsProb P 𝓛 D (S^[j] ω)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => min_le_left _ _
  linarith

/-- The information between the past and the first `m` symbols is `o(m)`. -/
theorem info_past_isLittleO (hS : MeasurePreserving S P P) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ)
    (hL : 𝓛.comap S = 𝓛 ⊔ MeasurableSpace.comap D ‹_›) {U : ∀ j, Ω → (Fin j → ι)}
    (hU : ∀ j, Measurable (U j)) (hmono : Monotone fun j => MeasurableSpace.comap (U j) inferInstance)
    (hsup : ⨆ j, MeasurableSpace.comap (U j) inferInstance = 𝓛)
    (hblock : ∀ j, block S D j = U j ∘ S^[j]) :
    (fun m : ℕ => info P 𝓛 ⊥ (block S D m)) =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
      Tendsto (fun m : ℕ => H P ⊥ (block S D m) / m) atTop (𝓝 (H P 𝓛 D)) := by
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun j => MeasurableSpace.comap (U j) inferInstance
      mono' := hmono
      le' := fun j => (hU j).comap_le }
  have h1 := tendsto_H (P := P) ℱ hD
  have e1 : (⨆ j, ℱ j : MeasurableSpace Ω) = 𝓛 := hsup
  rw [e1] at h1
  have h2 := h1.cesaro
  have h3 : ∀ m, H P ⊥ (block S D m) = ∑ j ∈ Finset.range m, H P (ℱ j) D := fun m => by
    rw [H_block hS.measurable hD bot_le m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bot_sup_eq, hblock j, ← MeasurableSpace.comap_comp]
    exact H_comap (hS.iterate j) (hU j).comap_le hD
  have h4 : Tendsto (fun m : ℕ => H P ⊥ (block S D m) / m) atTop (𝓝 (H P 𝓛 D)) := by
    refine h2.congr fun m => ?_
    rw [h3 m, div_eq_inv_mul]
  refine ⟨?_, h4⟩
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with m hm h0
    exact absurd h0 (by positivity))]
  have h5 := h4.sub_const (H P 𝓛 D)
  rw [sub_self] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [info, bot_sup_eq, H_block_past hS hD h𝓛 hL m]
  field_simp

end NormalityBeyondPisot
