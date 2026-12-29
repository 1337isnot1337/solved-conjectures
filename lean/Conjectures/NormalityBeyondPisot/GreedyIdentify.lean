import Conjectures.NormalityBeyondPisot.GreedyEntropy

/-!
# Equality of the conditional laws and the Parry measure

The equality case of the Gibbs inequality determines the conditional law of the digit given the
remainder. Iterating the resulting transfer identity bounds the mass of every interval by a multiple
of its length, and uniqueness of the absolutely continuous invariant law finishes the argument.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The pointwise Gibbs inequality. -/
lemma gibbs_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → p = 0) :
    negMulLog p + p * log q ≤ q - p ∧ (negMulLog p + p * log q = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp0
  · refine ⟨by simpa using hq, fun h => by simpa using h⟩
  have hq0 : 0 < q := lt_of_le_of_ne hq fun h' => hp0.ne' (h h'.symm)
  have e : negMulLog p + p * log q = p * log (q / p) := by
    rw [log_div hq0.ne' hp0.ne', negMulLog]; ring
  have e2 : q - p = p * (q / p - 1) := by field_simp
  have hr : 0 < q / p := by positivity
  rw [e, e2]
  refine ⟨mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hp0.le, fun h' => ?_⟩
  by_contra hne
  have : q / p ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hp0.ne').1 h1).symm
  exact (log_lt_sub_one_of_pos hr this).ne (mul_left_cancel₀ hp0.ne' h')

variable {b : ℝ} (hb : 1 < b)
include hb

lemma branchWeight_nonneg (j : ℕ) (v : ℝ) : 0 ≤ branchWeight b j v := by
  have hb0 : 0 < b := by linarith
  rw [branchWeight]; split_ifs
  · exact div_nonneg (parryDensity_nonneg hb _) (mul_nonneg hb0.le (parryDensity_nonneg hb _))
  · exact le_rfl

lemma sum_branchWeight {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    ∑ j : Fin (⌊b⌋₊ + 1), branchWeight b j v = 1 := by
  have hb0 : 0 < b := by linarith
  have h1 := one_le_parryDensity hb hv
  rw [Fin.sum_univ_eq_sum_range (fun j => branchWeight b j v)]
  have : ∀ j : ℕ, branchWeight b j v = (if (j : ℝ) + v < b then parryDensity b (b⁻¹ * (j + v)) else 0)
      / (b * parryDensity b v) := fun j => by
    rw [branchWeight]; split_ifs <;> simp
  simp only [this]
  rw [← Finset.sum_div, parryDensity_branch hb hv, div_self (by positivity)]

lemma branchWeight_pos_iff {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (j : ℕ) (h : (j : ℝ) + v < b) :
    (b * (b / (b - 1)))⁻¹ ≤ branchWeight b j v := by
  have hb0 : 0 < b := by linarith
  have h0 : b⁻¹ * ((j : ℝ) + v) ∈ Ico (0 : ℝ) 1 :=
    ⟨by have := hv.1; positivity, by rwa [inv_mul_lt_iff₀ hb0, mul_one]⟩
  have h1 := one_le_parryDensity hb hv
  have h2 := one_le_parryDensity hb h0
  have h3 := parryDensity_le hb v
  rw [branchWeight, ite_eq_left h, ← one_div]
  exact div_le_div₀ (by linarith) h2 (by positivity) (by gcongr)

lemma branchWeight_le_one {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (j : Fin (⌊b⌋₊ + 1)) :
    branchWeight b j v ≤ 1 := by
  rw [← sum_branchWeight hb hv]
  exact Finset.single_le_sum (f := fun j : Fin (⌊b⌋₊ + 1) => branchWeight b j v)
    (fun j _ => branchWeight_nonneg hb j v) (Finset.mem_univ j)

lemma abs_log_branchWeight_le {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (j : Fin (⌊b⌋₊ + 1)) :
    |log (branchWeight b j v)| ≤ |log ((b * (b / (b - 1)))⁻¹)| := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  by_cases h : ((j : ℕ) : ℝ) + v < b
  · have h1 := branchWeight_pos_iff hb hv j h
    have h2 := branchWeight_le_one hb hv j
    have h0 : 0 < (b * (b / (b - 1)))⁻¹ := by positivity
    have h3 := log_le_log h0 h1
    have h4 := log_nonpos (h0.le.trans h1) h2
    rw [abs_of_nonpos h4, abs_of_nonpos (h3.trans h4)]; linarith
  · rw [branchWeight, ite_eq_right h, log_zero, abs_zero]; exact abs_nonneg _

lemma log_branchWeight_digit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    branchWeight b (digit b x) (greedy b x)
      = parryDensity b x / (b * parryDensity b (greedy b x)) := by
  have hb0 : 0 < b := by linarith
  have h := digit_add hb hx
  rw [branchWeight, h, inv_mul_cancel_left₀ hb0.ne', ite_eq_left (by nlinarith [hx.2])]

/-- **The equality case**: the digit has the Parry transition probabilities given the remainder. -/
lemma cp_digit_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] (h01 : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1)
    (hinv : MeasurePreserving (greedy b) ν ν)
    (hH : log b ≤ H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b)) :
    ∀ᵐ x ∂ν, ∀ j : Fin (⌊b⌋₊ + 1),
      cp ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b ⁻¹' {j}) x
        = branchWeight b j (greedy b x) := by
  classical
  have hb0 : 0 < b := by linarith
  have hT : ∀ x, greedy b x ∈ Ico (0 : ℝ) 1 := fun x => ⟨greedy_nonneg b x, greedy_lt_one b x⟩
  have hD := measurable_digit b
  have hle : MeasurableSpace.comap (greedy b) inferInstance ≤ (inferInstance : MeasurableSpace ℝ) :=
    (measurable_greedy b).comap_le
  set p : Fin (⌊b⌋₊ + 1) → ℝ → ℝ := fun j =>
    cp ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b ⁻¹' {j}) with hp
  have hDj : ∀ j, MeasurableSet (digit b ⁻¹' {j}) := fun j => hD (measurableSet_singleton j)
  have hprob := cp_prob (P := ν) hle hD
  have hq0 := fun (j : Fin (⌊b⌋₊ + 1)) x => branchWeight_nonneg hb j (greedy b x)
  have hq1 := fun (j : Fin (⌊b⌋₊ + 1)) x => branchWeight_le_one hb (hT x) j
  have hlog : ∀ j : Fin (⌊b⌋₊ + 1),
      StronglyMeasurable[MeasurableSpace.comap (greedy b) inferInstance]
        fun x => log (branchWeight b j (greedy b x)) := fun j =>
    (((measurable_branchWeight b j).log).comp (comap_measurable (greedy b))).stronglyMeasurable
  have hlogi : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => log (branchWeight b j (greedy b x))) ν :=
    fun j => Integrable.of_bound ((hlog j).mono hle).aestronglyMeasurable _
      (Eventually.of_forall fun x => abs_log_branchWeight_le hb (hT x) j)
  have hzero : ∀ᵐ x ∂ν, ∀ j : Fin (⌊b⌋₊ + 1), branchWeight b j (greedy b x) = 0 → p j x = 0 := by
    rw [ae_all_iff]; intro j
    set A : Set ℝ := greedy b ⁻¹' {v | ((j : ℕ) : ℝ) + v < b} with hA
    have hAm : MeasurableSet[MeasurableSpace.comap (greedy b) inferInstance] A :=
      ⟨_, measurableSet_lt (measurable_const.add measurable_id) measurable_const, rfl⟩
    have h1 : ∫ x, Aᶜ.indicator (fun _ => (1 : ℝ)) x * p j x ∂ν = 0 := by
      rw [integral_mul_cp hle (hDj j) (stronglyMeasurable_const.indicator hAm.compl)
        ((integrable_const _).indicator (hle _ hAm.compl))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h01] with x hx
      by_cases h : x ∈ digit b ⁻¹' {j}
      · have h2 := digit_add hb hx
        rw [show digit b x = j from h] at h2
        have : x ∈ A := by
          change ((j : ℕ) : ℝ) + greedy b x < b
          rw [h2]; nlinarith [hx.2]
        simp [this]
      · simp [h]
    have h2 : Integrable (fun x => Aᶜ.indicator (fun _ => (1 : ℝ)) x * p j x) ν := by
      have : (fun x => Aᶜ.indicator (fun _ => (1 : ℝ)) x * p j x) = Aᶜ.indicator (p j) := by
        ext x; by_cases h : x ∈ A <;> simp [h]
      rw [this]; exact integrable_cp.indicator (hle _ hAm.compl)
    rw [integral_eq_zero_iff_of_nonneg_ae _ h2] at h1
    · filter_upwards [h1] with x hx h0
      by_cases h : x ∈ A
      · have h3 := branchWeight_pos_iff hb (hT x) j h
        rw [h0] at h3
        have : 0 < (b * (b / (b - 1)))⁻¹ := by
          have : 0 < b - 1 := by linarith
          positivity
        linarith
      · simpa [h] using hx
    · filter_upwards [hprob] with x hx
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hx.1 j)
  set F : ℝ → ℝ := fun x => ∑ j : Fin (⌊b⌋₊ + 1), (branchWeight b j (greedy b x) - p j x
    - (negMulLog (p j x) + p j x * log (branchWeight b j (greedy b x)))) with hF
  have hterm : ∀ᵐ x ∂ν, ∀ j : Fin (⌊b⌋₊ + 1), 0 ≤ branchWeight b j (greedy b x) - p j x
      - (negMulLog (p j x) + p j x * log (branchWeight b j (greedy b x))) := by
    filter_upwards [hprob, hzero] with x h1 h2 j
    exact sub_nonneg.2 (gibbs_point (h1.1 j) (hq0 j x) (h2 j)).1
  have hi1 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => branchWeight b j (greedy b x)) ν := fun j =>
    Integrable.of_bound ((measurable_branchWeight b j).comp (measurable_greedy b)).aestronglyMeasurable
      1 (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hq0 j x)]; exact hq1 j x)
  have hi2 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (p j) ν := fun j => integrable_cp
  have hi3 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => negMulLog (p j x)) ν := fun j => integrable_term hle hD j
  have hi4 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => p j x * log (branchWeight b j (greedy b x))) ν := fun j => by
    refine Integrable.of_bound ((measurable_cp hle).aestronglyMeasurable.mul (hlogi j).1)
      |log ((b * (b / (b - 1)))⁻¹)| ?_
    filter_upwards [hprob] with x hx
    rw [norm_mul, Real.norm_of_nonneg (hx.1 j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx.2.1 j)).trans (abs_log_branchWeight_le hb (hT x) j)
  have hi6 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => branchWeight b j (greedy b x) - p j x) ν :=
    fun j => (hi1 j).sub (hi2 j)
  have hi7 : ∀ j : Fin (⌊b⌋₊ + 1),
      Integrable (fun x => negMulLog (p j x) + p j x * log (branchWeight b j (greedy b x))) ν :=
    fun j => (hi3 j).add (hi4 j)
  have hi8 : ∀ j : Fin (⌊b⌋₊ + 1), Integrable (fun x => branchWeight b j (greedy b x) - p j x
      - (negMulLog (p j x) + p j x * log (branchWeight b j (greedy b x)))) ν :=
    fun j => (hi6 j).sub (hi7 j)
  have hFi : Integrable F ν := integrable_finsetSum _ fun j _ => hi8 j
  have hcross : ∑ j : Fin (⌊b⌋₊ + 1), ∫ x, p j x * log (branchWeight b j (greedy b x)) ∂ν = - log b := by
    have e1 : ∀ j : Fin (⌊b⌋₊ + 1), ∫ x, p j x * log (branchWeight b j (greedy b x)) ∂ν
        = ∫ x, log (branchWeight b j (greedy b x)) * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x ∂ν :=
      fun j => by
        rw [← integral_mul_cp hle (hDj j) (hlog j) (hlogi j)]
        simp only [hp, mul_comm]
    simp only [e1]
    rw [← integral_finsetSum _ fun j _ => by
      have : (fun x => log (branchWeight b j (greedy b x))
          * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x)
          = (digit b ⁻¹' {j}).indicator fun x => log (branchWeight b j (greedy b x)) := by
        ext x; by_cases h : x ∈ digit b ⁻¹' {j}
        · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
        · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
      rw [this]; exact (hlogi j).indicator (hDj j)]
    have e2 : ∀ᵐ x ∂ν, ∑ j : Fin (⌊b⌋₊ + 1), log (branchWeight b j (greedy b x))
        * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x
        = log (parryDensity b x) - log (parryDensity b (greedy b x)) - log b := by
      filter_upwards [h01] with x hx
      rw [Finset.sum_eq_single (digit b x)]
      · have h1 := one_le_parryDensity hb hx
        have h2 := one_le_parryDensity hb (hT x)
        rw [indicator_of_mem (by simp), mul_one, log_branchWeight_digit hb hx,
          log_div (by positivity) (by positivity), log_mul hb0.ne' (by positivity)]
        ring
      · intro j _ hj
        rw [indicator_of_notMem (by simpa using hj.symm), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hl : Integrable (fun x => log (parryDensity b x)) ν := by
      refine Integrable.of_bound (measurable_parryDensity b).log.aestronglyMeasurable
        (log (b / (b - 1))) ?_
      filter_upwards [h01] with x hx
      have h1 := one_le_parryDensity hb hx
      rw [Real.norm_of_nonneg (log_nonneg h1)]
      exact log_le_log (by linarith) (parryDensity_le hb x)
    have hl2 : Integrable (fun x => log (parryDensity b (greedy b x))) ν := hinv.integrable_comp_of_integrable hl
    have hl3 : Integrable (fun x => log (parryDensity b x) - log (parryDensity b (greedy b x))) ν :=
      hl.sub hl2
    rw [integral_congr_ae e2, integral_sub hl3 (integrable_const _), integral_sub hl hl2,
      integral_const, probReal_univ, one_smul]
    have : ∫ x, log (parryDensity b (greedy b x)) ∂ν = ∫ x, log (parryDensity b x) ∂ν := by
      conv_rhs => rw [← hinv.map_eq]
      rw [integral_map (measurable_greedy b).aemeasurable
        (measurable_parryDensity b).log.aestronglyMeasurable]
    rw [this]; ring
  have hint : ∫ x, F x ∂ν ≤ 0 := by
    have e : ∫ x, F x ∂ν = (∫ x, ∑ j : Fin (⌊b⌋₊ + 1), branchWeight b j (greedy b x) ∂ν) - (∫ x, ∑ j, p j x ∂ν)
        - (H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b) + - log b) := by
      simp only [hF]
      rw [integral_finsetSum _ fun j _ => hi8 j,
        integral_finsetSum _ fun j _ => hi1 j, integral_finsetSum _ fun j _ => hi2 j, ← hcross,
        H_eq_sum hle hD, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_sub (hi6 j) (hi7 j), integral_sub (hi1 j) (hi2 j), integral_add (hi3 j) (hi4 j)]
    have e1 : ∫ x, ∑ j : Fin (⌊b⌋₊ + 1), branchWeight b j (greedy b x) ∂ν = 1 := by
      simp only [sum_branchWeight hb (hT _), integral_const, probReal_univ, one_smul]
    have e2 : ∫ x, ∑ j, p j x ∂ν = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hprob.mono fun x hx => hx.2.2)]
      simp
    rw [e, e1, e2]; linarith
  have hF0 : ∀ᵐ x ∂ν, 0 ≤ F x := hterm.mono fun x hx => Finset.sum_nonneg fun j _ => hx j
  have hFz : F =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hF0 hFi).1
    (le_antisymm hint (integral_nonneg_of_ae hF0))
  filter_upwards [hFz, hterm, hprob, hzero] with x h1 h2 h3 h4 j
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h2 j).1 h1 j (Finset.mem_univ j)
  exact (gibbs_point (h3.1 j) (hq0 j x) (h4 j)).2 (sub_eq_zero.1 h5).symm

omit hb in
/-- The transfer operator of the greedy map with respect to length. -/
noncomputable def transfer (b : ℝ) (G : ℝ → ℝ) (v : ℝ) : ℝ :=
  b⁻¹ * ∑ j : Fin (⌊b⌋₊ + 1), if ((j : ℕ) : ℝ) + v < b then G (b⁻¹ * ((j : ℕ) + v)) else 0

omit hb in
lemma measurable_transfer {G : ℝ → ℝ} (hG : Measurable G) : Measurable (transfer b G) :=
  (Finset.measurable_sum _ fun _ _ => Measurable.ite
    (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
    (hG.comp ((measurable_const.add measurable_id).const_mul _)) measurable_const).const_mul _

lemma transfer_mem {G : ℝ → ℝ} {M : ℝ} (hG : ∀ x, G x ∈ Icc 0 M) (v : ℝ) :
    transfer b G v ∈ Icc 0 (b⁻¹ * ((⌊b⌋₊ + 1 : ℕ) * M)) := by
  have hb0 : 0 < b := by linarith
  have hM : 0 ≤ M := (hG 0).1.trans (hG 0).2
  have h : ∀ j : Fin (⌊b⌋₊ + 1), (if ((j : ℕ) : ℝ) + v < b then G (b⁻¹ * ((j : ℕ) + v)) else 0)
      ∈ Icc 0 M := fun j => by
    split_ifs
    · exact hG _
    · exact ⟨le_rfl, hM⟩
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (h j).1), ?_⟩
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ M fun j _ => (h j).2).trans_eq ?_)
    (by positivity)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- After division by the Parry density the invariant law is invariant under the transfer
operator. -/
lemma integral_transfer {ν : Measure ℝ} [IsProbabilityMeasure ν] (h01 : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1)
    (hinv : MeasurePreserving (greedy b) ν ν)
    (hH : log b ≤ H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b))
    {G : ℝ → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, G x ∈ Icc 0 M) :
    ∫ x, G x / parryDensity b x ∂ν = ∫ x, transfer b G x / parryDensity b x ∂ν := by
  classical
  have hb0 : 0 < b := by linarith
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have hT : ∀ x, greedy b x ∈ Ico (0 : ℝ) 1 := fun x => ⟨greedy_nonneg b x, greedy_lt_one b x⟩
  have hD := measurable_digit b
  have hle : MeasurableSpace.comap (greedy b) inferInstance ≤ (inferInstance : MeasurableSpace ℝ) :=
    (measurable_greedy b).comap_le
  have hDj : ∀ j, MeasurableSet (digit b ⁻¹' {j}) := fun j => hD (measurableSet_singleton j)
  set φ : Fin (⌊b⌋₊ + 1) → ℝ → ℝ := fun j v =>
    if ((j : ℕ) : ℝ) + v < b then G (b⁻¹ * ((j : ℕ) + v)) / parryDensity b (b⁻¹ * ((j : ℕ) + v)) else 0
    with hφ
  have hφm : ∀ j, Measurable (φ j) := fun j => Measurable.ite
    (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
    ((hG.comp ((measurable_const.add measurable_id).const_mul _)).div
      ((measurable_parryDensity b).comp ((measurable_const.add measurable_id).const_mul _)))
    measurable_const
  have hφb : ∀ j, ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ φ j v ∧ φ j v ≤ M := fun j v hv => by
    simp only [hφ]
    split_ifs with h
    · have h0 : b⁻¹ * (((j : ℕ) : ℝ) + v) ∈ Ico (0 : ℝ) 1 :=
        ⟨by have := hv.1; positivity, by rwa [inv_mul_lt_iff₀ hb0, mul_one]⟩
      have h1 := one_le_parryDensity hb h0
      have h2 := hM (b⁻¹ * (((j : ℕ) : ℝ) + v))
      exact ⟨div_nonneg h2.1 (by linarith), (div_le_self h2.1 h1).trans h2.2⟩
    · exact ⟨le_rfl, hM0⟩
  have hs : ∀ j, StronglyMeasurable[MeasurableSpace.comap (greedy b) inferInstance]
      fun x => φ j (greedy b x) := fun j => ((hφm j).comp (comap_measurable (greedy b))).stronglyMeasurable
  have hi : ∀ j, Integrable (fun x => φ j (greedy b x)) ν := fun j =>
    Integrable.of_bound ((hs j).mono hle).aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hφb j _ (hT x)).1]; exact (hφb j _ (hT x)).2)
  have hind : ∀ j, (fun x => φ j (greedy b x) * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x)
      = (digit b ⁻¹' {j}).indicator fun x => φ j (greedy b x) := fun j => by
    ext x; by_cases h : x ∈ digit b ⁻¹' {j}
    · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have e1 : ∀ᵐ x ∂ν, G x / parryDensity b x
      = ∑ j, φ j (greedy b x) * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [h01] with x hx
    rw [Finset.sum_eq_single (digit b x)]
    · have h := digit_add hb hx
      rw [indicator_of_mem (by simp), mul_one]
      simp only [hφ]
      rw [h, inv_mul_cancel_left₀ hb0.ne', ite_eq_left (by nlinarith [hx.2])]
    · intro j _ hj
      rw [indicator_of_notMem (by simpa using hj.symm), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcp := cp_digit_eq hb h01 hinv hH
  have e2 : ∀ j, ∫ x, φ j (greedy b x) * (digit b ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x ∂ν
      = ∫ x, φ j (greedy b x) * branchWeight b j (greedy b x) ∂ν := fun j => by
    rw [← integral_mul_cp hle (hDj j) (hs j) (hi j)]
    refine integral_congr_ae ?_
    filter_upwards [hcp] with x hx
    rw [hx j]
  have e3 : ∀ x, ∑ j, φ j (greedy b x) * branchWeight b j (greedy b x)
      = transfer b G (greedy b x) / parryDensity b (greedy b x) := fun x => by
    have hv := hT x
    have h1 := one_le_parryDensity hb hv
    rw [transfer, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hφ, branchWeight]
    split_ifs with h
    · have h0 : b⁻¹ * (((j : ℕ) : ℝ) + greedy b x) ∈ Ico (0 : ℝ) 1 :=
        ⟨by have := hv.1; positivity, by rwa [inv_mul_lt_iff₀ hb0, mul_one]⟩
      have h2 := one_le_parryDensity hb h0
      have h3 : parryDensity b (b⁻¹ * (((j : ℕ) : ℝ) + greedy b x)) ≠ 0 := by linarith
      rw [div_mul_div_comm, mul_comm (G _), mul_div_mul_left _ _ h3, ← div_div, inv_mul_eq_div,
        div_right_comm, inv_mul_eq_div]
    · simp
  have hi5 : ∀ j, Integrable (fun x => φ j (greedy b x) * branchWeight b j (greedy b x)) ν := fun j => by
    refine Integrable.of_bound ((hφm j).mul (measurable_branchWeight b j)
      |>.comp (measurable_greedy b)).aestronglyMeasurable M (Eventually.of_forall fun x => ?_)
    have h1 := hφb j _ (hT x)
    have h2 := branchWeight_nonneg hb j (greedy b x)
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2)]
    exact (mul_le_of_le_one_right h1.1 (branchWeight_le_one hb (hT x) j)).trans h1.2
  rw [integral_congr_ae e1, integral_finsetSum _ fun j _ => by
    rw [hind j]; exact (hi j).indicator (hDj j)]
  simp only [e2]
  rw [← integral_finsetSum _ fun j _ => hi5 j]
  simp only [e3]
  conv_rhs => rw [← hinv.map_eq]
  rw [integral_map (measurable_greedy b).aemeasurable]
  exact ((measurable_transfer hG).div (measurable_parryDensity b)).aestronglyMeasurable

lemma exists_iterate_transfer_mem {G : ℝ → ℝ} {M : ℝ} (hG : Measurable G) (hM : ∀ x, G x ∈ Icc 0 M)
    (n : ℕ) : Measurable ((transfer b)^[n] G) ∧ ∃ M', ∀ x, (transfer b)^[n] G x ∈ Icc 0 M' := by
  induction n with
  | zero => exact ⟨hG, M, hM⟩
  | succ n ih =>
    obtain ⟨h1, M', h2⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨measurable_transfer h1, _, transfer_mem hb h2⟩

lemma integral_iterate_transfer {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1) (hinv : MeasurePreserving (greedy b) ν ν)
    (hH : log b ≤ H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b))
    {G : ℝ → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, G x ∈ Icc 0 M) (n : ℕ) :
    ∫ x, G x / parryDensity b x ∂ν = ∫ x, (transfer b)^[n] G x / parryDensity b x ∂ν := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, M', h2⟩ := exists_iterate_transfer_mem hb hG hM n
    rw [ih, integral_transfer hb h01 hinv hH h1 h2, Function.iterate_succ_apply']

/-- The iterated transfer operator counts preimages. -/
lemma iterate_transfer_eq (A : Set ℝ) (n : ℕ) : ∀ v ∈ Ico (0 : ℝ) 1, ∃ F : Finset ℝ,
    (∀ u ∈ F, u ∈ Ico (0 : ℝ) 1 ∧ u ∈ A ∧ (greedy b)^[n] u = v) ∧
      (transfer b)^[n] (A.indicator fun _ => 1) v = (b⁻¹) ^ n * F.card := by
  classical
  have hb0 : 0 < b := by linarith
  induction n with
  | zero =>
    intro v hv
    by_cases h : v ∈ A
    · exact ⟨{v}, by simp [h, hv.1, hv.2], by simp [h]⟩
    · exact ⟨∅, by simp, by simp [h]⟩
  | succ n ih =>
    intro v hv
    have hy : ∀ j : ℕ, (j : ℝ) + v < b → b⁻¹ * ((j : ℝ) + v) ∈ Ico (0 : ℝ) 1 := fun j h =>
      ⟨by have := hv.1; positivity, by rwa [inv_mul_lt_iff₀ hb0, mul_one]⟩
    choose! F hF1 hF2 using ih
    refine ⟨(Finset.univ.filter fun j : Fin (⌊b⌋₊ + 1) => ((j : ℕ) : ℝ) + v < b).biUnion
      fun j => F (b⁻¹ * ((j : ℕ) + v)), ?_, ?_⟩
    · intro u hu
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.1 hu
      have hj := (Finset.mem_filter.1 hj).2
      obtain ⟨h1, h2, h3⟩ := hF1 _ (hy j hj) u hu
      exact ⟨h1, h2, by rw [Function.iterate_succ_apply', h3, greedy_digit hb j hv]⟩
    · rw [Finset.card_biUnion, Function.iterate_succ_apply', transfer, Nat.cast_sum,
        Finset.sum_filter, pow_succ', mul_assoc]
      · refine congrArg (b⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · exact hF2 _ (hy j h)
        · simp
      · intro i hi j hj hij
        refine Finset.disjoint_left.2 fun u hu hu' => ?_
        have h1 := (hF1 _ (hy i (Finset.mem_filter.1 hi).2) u hu).2.2
        have h2 := (hF1 _ (hy j (Finset.mem_filter.1 hj).2) u hu').2.2
        rw [h1] at h2
        have h3 := mul_left_cancel₀ (inv_ne_zero hb0.ne') h2
        exact hij (Fin.ext (by exact_mod_cast add_right_cancel h3))

/-- **Identification by entropy.** An invariant probability of the greedy map on `[0, 1)` whose
dyadic cells `[X]_n` have entropy `n log 2 + o(n)` in nats is the Parry measure. -/
theorem eq_parry_of_entropy {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ν (Ico (0 : ℝ) 1)ᶜ = 0) (hinv : ν.map (greedy b) = ν)
    (hH : Tendsto (fun n : ℕ => H ν ⊥ (cell n) / n) atTop (𝓝 (log 2))) : ν = parry b := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hae : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1 := h01
  have hmp : MeasurePreserving (greedy b) ν ν := ⟨measurable_greedy b, hinv⟩
  have hlog := log_le_H_digit hb hae hmp hH
  set C := b / (b - 1) with hC
  have hC0 : 0 < C := by positivity
  have key : ∀ c D : ℝ, 0 ≤ D → ν (Icc c (c + D)) ≤ ENNReal.ofReal (C * C * D) := by
    intro c D hD
    set G : ℝ → ℝ := (Icc c (c + D)).indicator fun _ => 1 with hG
    have hGm : Measurable G := measurable_const.indicator measurableSet_Icc
    have hG1 : ∀ x, G x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨indicator_nonneg (fun _ _ => zero_le_one) _, indicator_le_self' (fun _ _ => zero_le_one) x⟩
    have hGi : Integrable G ν := (integrable_const _).indicator measurableSet_Icc
    have hdiv : ∀ {f : ℝ → ℝ} {M : ℝ}, Measurable f → (∀ x, f x ∈ Icc 0 M) →
        Integrable (fun x => f x / parryDensity b x) ν := fun {f M} hf hM => by
      refine Integrable.of_bound (hf.div (measurable_parryDensity b)).aestronglyMeasurable M ?_
      filter_upwards [hae] with x hx
      have h1 := one_le_parryDensity hb hx
      rw [Real.norm_of_nonneg (div_nonneg (hM x).1 (by linarith))]
      exact (div_le_self (hM x).1 h1).trans (hM x).2
    have h1 : ν.real (Icc c (c + D)) ≤ C * ∫ x, G x / parryDensity b x ∂ν := by
      rw [← integral_const_mul]
      have e : ν.real (Icc c (c + D)) = ∫ x, G x ∂ν := (integral_ind measurableSet_Icc).symm
      rw [e]
      refine integral_mono_ae hGi ((hdiv hGm hG1).const_mul _) ?_
      filter_upwards [hae] with x hx
      have h1 := one_le_parryDensity hb hx
      have h2 := parryDensity_le hb x
      have h3 := (hG1 x).1
      rw [← mul_div_assoc, le_div_iff₀ (by linarith), mul_comm C]
      exact mul_le_mul_of_nonneg_left h2 h3
    have h2 : ∀ n : ℕ, ∫ x, G x / parryDensity b x ∂ν ≤ D * C + 2 * ((n + 1) * (b⁻¹) ^ n) := by
      intro n
      rw [integral_iterate_transfer hb hae hmp hlog hGm hG1 n]
      obtain ⟨g1, M', g2⟩ := exists_iterate_transfer_mem hb hGm hG1 n
      have h3 : ∫ x, (transfer b)^[n] G x / parryDensity b x ∂ν
          ≤ ∫ _, (D * C + 2 * ((n + 1) * (b⁻¹) ^ n)) ∂ν := by
        refine integral_mono_ae (hdiv g1 g2) (integrable_const _) ?_
        filter_upwards [hae] with v hv
        refine (div_le_self (g2 v).1 (one_le_parryDensity hb hv)).trans ?_
        obtain ⟨F, hF1, hF2⟩ := iterate_transfer_eq hb (Icc c (c + D)) n v hv
        have h4 := card_preimages_le hb n hD hF1
        have e : (transfer b)^[n] G v = (b⁻¹) ^ n * F.card := hF2
        rw [e]
        have hbn : (b⁻¹) ^ n * b ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
        have h5 : ∑ l ∈ Finset.range (n + 1), (D * b ^ (n - l) + 2) ≤ D * b ^ n * C + 2 * (n + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          have h6 : ∑ l ∈ Finset.range (n + 1), b ^ (n - l) ≤ b ^ n * C := by
            have h7 : ∑ l ∈ Finset.range (n + 1), b ^ (n - l)
                = b ^ n * ∑ l ∈ Finset.range (n + 1), (b⁻¹) ^ l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l hl => ?_
              have hl : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
              rw [pow_sub₀ _ hb0.ne' hl, inv_pow]
            rw [h7]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine ((summable_pow_inv hb).sum_le_tsum _ fun l _ => by positivity).trans_eq ?_
            rw [tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb), hC]
            field_simp
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h6 hD]
        calc (b⁻¹) ^ n * (F.card : ℝ) ≤ (b⁻¹) ^ n * (D * b ^ n * C + 2 * (n + 1)) :=
              mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
          _ = D * C + 2 * ((n + 1) * (b⁻¹) ^ n) := by linear_combination D * C * hbn
      simpa using h3
    have h3 : Tendsto (fun n : ℕ => D * C + 2 * (((n : ℝ) + 1) * (b⁻¹) ^ n)) atTop (𝓝 (D * C + 2 * 0)) := by
      refine (Tendsto.const_mul _ ?_).const_add _
      have h4 := tendsto_self_mul_const_pow_of_lt_one (r := b⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ hb)
      simpa [add_mul] using h4.add (pow_inv_tendsto hb)
    have h4 := ge_of_tendsto' h3 h2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    calc _ ≤ C * (D * C + 2 * 0) := mul_le_mul_of_nonneg_left h4 hC0.le
      _ = _ := by ring
  have hac : ν ≪ volume := (Measure.absolutelyContinuous_of_le (le_smul_volume key)).trans
    Measure.smul_absolutelyContinuous
  exact BugeaudCantorSelfNormal.eq_parry hb
    (measure_mono_null (compl_subset_compl.2 Ico_subset_Icc_self) h01) hac hinv

end NormalityBeyondPisot
