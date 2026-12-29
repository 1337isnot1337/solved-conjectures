import Conjectures.NormalityBeyondPisot.Criterion
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Information under a bounded change of measure

If `P' ≤ C P` then the information between a σ-algebra and a finite observable under `P'` is at
most `log C + C (I + 1)`, where `I` is the information under `P`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

namespace NormalityBeyondPisot

section finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `x log (x / y) ≥ x - y`. -/
lemma sub_le_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    x - y ≤ x * log x - x * log y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy
  · have hy' : 0 < y := lt_of_le_of_ne hy fun h0 => hx.ne' (h h0.symm)
    have h1 := log_le_sub_one_of_pos (div_pos hy' hx)
    rw [log_div hy'.ne' hx.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : x * (y / x - 1) = y - x := by field_simp
    linarith

/-- The mutual information of a finite joint distribution. -/
noncomputable def mutualInfo (p : ι → κ → ℝ) : ℝ :=
  ∑ i, negMulLog (∑ j, p i j) + ∑ j, negMulLog (∑ i, p i j) - ∑ i, ∑ j, negMulLog (p i j)

lemma mutualInfo_eq (p : ι → κ → ℝ) :
    mutualInfo p = ∑ i, ∑ j, p i j * (log (p i j) - log (∑ j', p i j') - log (∑ i', p i' j)) := by
  have h1 : ∑ i, negMulLog (∑ j, p i j) = ∑ i, ∑ j, -(p i j * log (∑ j', p i j')) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  have h2 : ∑ j, negMulLog (∑ i, p i j) = ∑ i, ∑ j, -(p i j * log (∑ i', p i' j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  rw [mutualInfo, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [negMulLog]; ring

/-- The finite form of the comparison. -/
lemma mutualInfo_le {p p' : ι → κ → ℝ} {C : ℝ} (hC : 0 < C) (h0 : ∀ i j, 0 ≤ p i j)
    (h0' : ∀ i j, 0 ≤ p' i j) (h1 : ∑ i, ∑ j, p i j = 1) (h1' : ∑ i, ∑ j, p' i j = 1)
    (hle : ∀ i j, p' i j ≤ C * p i j) : mutualInfo p' ≤ log C + C * (mutualInfo p + 1) := by
  set r : ι → ℝ := fun i => ∑ j, p i j with hr
  set s : κ → ℝ := fun j => ∑ i, p i j with hs
  set r' : ι → ℝ := fun i => ∑ j, p' i j with hr'
  set s' : κ → ℝ := fun j => ∑ i, p' i j with hs'
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => h0 i j
  have hs0 : ∀ j, 0 ≤ s j := fun j => Finset.sum_nonneg fun i _ => h0 i j
  have hr0' : ∀ i, 0 ≤ r' i := fun i => Finset.sum_nonneg fun j _ => h0' i j
  have hs0' : ∀ j, 0 ≤ s' j := fun j => Finset.sum_nonneg fun i _ => h0' i j
  have hpr : ∀ i j, p i j ≤ r i := fun i j =>
    Finset.single_le_sum (f := fun j => p i j) (fun j _ => h0 i j) (Finset.mem_univ j)
  have hps : ∀ i j, p i j ≤ s j := fun i j =>
    Finset.single_le_sum (f := fun i => p i j) (fun i _ => h0 i j) (Finset.mem_univ i)
  have hrle : ∀ i, r' i ≤ C * r i := fun i => by
    rw [hr, hr', Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hle i j
  have hsle : ∀ j, s' j ≤ C * s j := fun j => by
    rw [hs, hs', Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hle i j
  have hsum : ∑ j, s j = 1 := by rw [hs, Finset.sum_comm]; exact h1
  have hsum' : ∑ j, s' j = 1 := by rw [hs', Finset.sum_comm]; exact h1'
  set L : ι → κ → ℝ := fun i j => log (p i j) - log (r i) - log (s j) with hL
  -- the relative entropies of the marginals are nonnegative
  have hk1 : 0 ≤ ∑ i, r' i * (log (r' i) - log (r i)) := by
    have : ∑ i, (r' i - r i) ≤ ∑ i, r' i * (log (r' i) - log (r i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_sub]
      exact sub_le_mul_log (hr0' i) (hr0 i) fun h => le_antisymm (by simpa [h] using hrle i) (hr0' i)
    rw [Finset.sum_sub_distrib] at this
    have e1 : ∑ i, r' i = 1 := h1'
    have e2 : ∑ i, r i = 1 := h1
    linarith
  have hk2 : 0 ≤ ∑ j, s' j * (log (s' j) - log (s j)) := by
    have : ∑ j, (s' j - s j) ≤ ∑ j, s' j * (log (s' j) - log (s j)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_sub]
      exact sub_le_mul_log (hs0' i) (hs0 i) fun h => le_antisymm (by simpa [h] using hsle i) (hs0' i)
    rw [Finset.sum_sub_distrib] at this
    linarith
  -- the pointwise bound
  have hpt : ∀ i j, p' i j * (log (p' i j) - log (r' i) - log (s' j)) ≤ p' i j * log C
      + C * (p i j * L i j + r i * s j) - p' i j * (log (r' i) - log (r i))
      - p' i j * (log (s' j) - log (s j)) := by
    intro i j
    have hrs := mul_nonneg (hr0 i) (hs0 j)
    -- the negative part of `L`
    have hneg : 0 ≤ p i j * L i j + r i * s j := by
      rcases (h0 i j).eq_or_lt with h | h
      · rw [← h]; simpa using hrs
      · have hr1 : 0 < r i := h.trans_le (hpr i j)
        have hs1 : 0 < s j := h.trans_le (hps i j)
        have := sub_le_mul_log (h0 i j) hrs (fun h' => absurd h' (by positivity))
        rw [log_mul hr1.ne' hs1.ne'] at this
        simp only [hL]
        have := h.le
        linarith
    rcases (h0' i j).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, zero_add, sub_zero]; positivity
    · have hp : 0 < p i j := by
        have := h.trans_le (hle i j)
        exact pos_of_mul_pos_right this hC.le
      have h2 : log (p' i j) ≤ log C + log (p i j) := by
        rw [← log_mul hC.ne' hp.ne']; exact log_le_log h (hle i j)
      have h3 : p' i j * L i j ≤ C * (p i j * L i j + r i * s j) := by
        rcases le_total 0 (L i j) with hL0 | hL0
        · calc p' i j * L i j ≤ C * p i j * L i j := by gcongr; exact hle i j
            _ ≤ _ := by nlinarith [mul_nonneg hC.le hrs]
        · exact (mul_nonpos_of_nonneg_of_nonpos h.le hL0).trans (mul_nonneg hC.le hneg)
      have h4 := mul_le_mul_of_nonneg_left h2 h.le
      simp only [hL] at h3 ⊢
      linarith
  rw [mutualInfo_eq p', mutualInfo_eq p]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have e3 : ∑ i, ∑ j, p' i j * (log (s' j) - log (s j)) = ∑ j, s' j * (log (s' j) - log (s j)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
  have e4 : ∑ i, r i = 1 := h1
  rw [e3, h1', hsum, e4]
  simp only [hL] at *
  linarith

end finite

section measure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P P' : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P'] {ι κ : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {W : Ω → ι} {V : Ω → κ}

lemma H_bot (hW : Measurable W) : H P ⊥ W = ∑ i, negMulLog (P.real (W ⁻¹' {i})) := by
  rw [H_eq_sum bot_le hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cp_bot (hW (measurableSet_singleton i))]
  simp

/-- The information carried by a finite observable. -/
lemma info_comap_eq (hW : Measurable W) (hV : Measurable V) :
    info P (MeasurableSpace.comap V inferInstance) ⊥ W
      = mutualInfo fun i j => P.real (V ⁻¹' {i} ∩ W ⁻¹' {j}) := by
  have h1 := H_prod (P := P) (m := ⊥) bot_le hV hW
  have e1 : ∀ i, ∑ j, P.real (V ⁻¹' {i} ∩ W ⁻¹' {j}) = P.real (V ⁻¹' {i}) := fun i => by
    rw [← measureReal_biUnion_finset]
    · congr 1; ext ω; simp
    · intro j _ j' _ hjj
      refine Disjoint.inter_left' _ (Disjoint.inter_right' _ ?_)
      exact disjoint_left.2 fun ω h1 h2 => hjj (h1.symm.trans h2)
    · exact fun j _ => (hV (measurableSet_singleton i)).inter (hW (measurableSet_singleton j))
  have e2 : ∀ j, ∑ i, P.real (V ⁻¹' {i} ∩ W ⁻¹' {j}) = P.real (W ⁻¹' {j}) := fun j => by
    rw [← measureReal_biUnion_finset]
    · congr 1; ext ω; simp
    · intro j _ j' _ hjj
      refine Disjoint.inter_left _ (Disjoint.inter_right _ ?_)
      exact disjoint_left.2 fun ω h1 h2 => hjj (h1.symm.trans h2)
    · exact fun i _ => (hV (measurableSet_singleton i)).inter (hW (measurableSet_singleton j))
  rw [info, mutualInfo]
  simp only [e1, e2]
  rw [← H_bot hV, ← H_bot hW]
  have e3 : ∑ i, ∑ j, negMulLog (P.real (V ⁻¹' {i} ∩ W ⁻¹' {j})) = H P ⊥ fun ω => (V ω, W ω) := by
    rw [H_bot (hV.prodMk hW), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; ext ω; simp
  rw [e3]
  linarith

lemma info_comap_le_of_le {C : ℝ} (hC : 0 < C) (hle : P' ≤ ENNReal.ofReal C • P) (hW : Measurable W)
    (hV : Measurable V) : info P' (MeasurableSpace.comap V inferInstance) ⊥ W
      ≤ log C + C * (info P (MeasurableSpace.comap V inferInstance) ⊥ W + 1) := by
  rw [info_comap_eq hW hV, info_comap_eq hW hV]
  have h1 : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      ∑ i, ∑ j, P.real (V ⁻¹' {i} ∩ W ⁻¹' {j}) = 1 := fun P _ => by
    have hm := hV.prodMk hW
    rw [← Fintype.sum_prod_type (f := fun q : κ × ι => P.real (V ⁻¹' {q.1} ∩ W ⁻¹' {q.2})),
      ← measureReal_biUnion_finset, ← probReal_univ (μ := P)]
    · congr 1; ext ω; simp
    · intro q _ q' _ hqq
      refine disjoint_left.2 fun ω h1 h2 => hqq (Prod.ext ?_ ?_)
      · exact h1.1.symm.trans h2.1
      · exact h1.2.symm.trans h2.2
    · exact fun q _ => (hV (measurableSet_singleton q.1)).inter (hW (measurableSet_singleton q.2))
  refine mutualInfo_le hC (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg) (h1 P) (h1 P')
    fun i j => ?_
  have h2 := hle (V ⁻¹' {i} ∩ W ⁻¹' {j})
  rw [Measure.smul_apply, smul_eq_mul] at h2
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h3

/-- **Information under a bounded change of measure.** -/
theorem info_le_of_le {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    {lam : Ω → A} (hlam : Measurable lam) {C : ℝ} (hC : 0 < C) (hle : P' ≤ ENNReal.ofReal C • P)
    (hW : Measurable W) : info P' (MeasurableSpace.comap lam inferInstance) ⊥ W
      ≤ log C + C * (info P (MeasurableSpace.comap lam inferInstance) ⊥ W + 1) := by
  classical
  set s := MeasurableSpace.natGeneratingSequence A with hs
  have hsm : ∀ n, MeasurableSet (s n) := MeasurableSpace.measurableSet_natGeneratingSequence
  set V : (n : ℕ) → Ω → (Fin n → Bool) := fun n ω i => decide (lam ω ∈ s i) with hV
  have hVlam : ∀ n, Measurable[MeasurableSpace.comap lam inferInstance] (V n) := fun n => by
    refine @measurable_pi_iff _ _ _ (MeasurableSpace.comap lam inferInstance) _ _ |>.2 fun i => ?_
    refine measurable_to_bool ?_
    exact ⟨s i, hsm i, by ext ω; simp [hV]⟩
  have hVm : ∀ n, Measurable (V n) := fun n => (hVlam n).mono hlam.comap_le le_rfl
  have hmono : Monotone fun n => MeasurableSpace.comap (V n) inferInstance := by
    intro n n' h
    have e : V n = (fun v : Fin n' → Bool => fun i : Fin n => v ⟨i, i.2.trans_le h⟩) ∘ V n' := rfl
    dsimp only
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n => MeasurableSpace.comap (V n) inferInstance
      mono' := hmono
      le' := fun n => (hVm n).comap_le }
  have hsup : (⨆ n, ℱ n : MeasurableSpace Ω) = MeasurableSpace.comap lam inferInstance := by
    refine le_antisymm (iSup_le fun n => (hVlam n).comap_le) ?_
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence A, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine le_iSup (fun n => (ℱ n : MeasurableSpace Ω)) (n + 1) _ ?_
    refine ⟨{v | v (Fin.last n) = true}, .of_discrete, ?_⟩
    ext ω; simp [hV, hs]
  have hlim : ∀ (P : Measure Ω) [IsProbabilityMeasure P], Tendsto (fun n => info P (ℱ n) ⊥ W) atTop
      (𝓝 (info P (MeasurableSpace.comap lam inferInstance) ⊥ W)) := fun P _ => by
    have h1 := tendsto_H (P := P) ℱ hW
    rw [hsup] at h1
    simp only [info, bot_sup_eq]
    exact h1.const_sub _
  refine le_of_tendsto_of_tendsto' (hlim P') (((hlim P).add_const 1).const_mul C |>.const_add (log C))
    fun n => info_comap_le_of_le hC hle hW (hVm n)

end measure

end NormalityBeyondPisot
