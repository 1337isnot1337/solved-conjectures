import Conjectures.NormalityBeyondPisot.History
import Conjectures.NormalityBeyondPisot.GreedyCount

/-!
# Hölder regularity from exponential decay on greedy cylinders

If the mass of the greedy cylinder of depth `m` around a typical point decays exponentially, the
law is Hölder regular on sets of large measure and has no atoms.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The points of `[0, 1)` with the same first `m` digits as `y`. -/
def digCell (a : ℝ) (m : ℕ) (y : ℝ) : Set ℝ := {v | v ∈ Ico (0 : ℝ) 1 ∧ digs a m v = digs a m y}

lemma measurable_digCell_mass (a : ℝ) (m : ℕ) :
    Measurable fun q : Law × ℝ => (ofLaw q.1).real (digCell a m q.2) := by
  intro T hT
  have e : (fun q : Law × ℝ => (ofLaw q.1).real (digCell a m q.2)) ⁻¹' T
      = ⋃ w : List ℕ, {q : Law × ℝ | digs a m q.2 ∈ ({w} : Set (List ℕ))} ∩
        {q | (ofLaw q.1).real {v | v ∈ Ico (0 : ℝ) 1 ∧ digs a m v = w} ∈ T} := by
    ext q
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, digCell]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨w, rfl, h⟩; exact h
  rw [e]
  refine MeasurableSet.iUnion fun w => (measurable_snd (measurableSet_digs a m {w})).inter ?_
  have h1 : MeasurableSet {v : ℝ | v ∈ Ico (0 : ℝ) 1 ∧ digs a m v = w} :=
    measurableSet_Ico.inter (measurableSet_digs a m {w})
  exact (((Kernel.measurable_coe ofLaw h1).comp measurable_fst).ennreal_toReal) hT

/-- The pairs whose cylinders of depth at least `m₀` have mass at most `exp (-η m)`. -/
def decaySet (a η : ℝ) (m₀ : ℕ) : Set (Law × ℝ) :=
  {q | q.2 ∈ Ico (0 : ℝ) 1 ∧ ∀ m, m₀ ≤ m → (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))}

lemma measurableSet_decaySet (a η : ℝ) (m₀ : ℕ) : MeasurableSet (decaySet a η m₀) := by
  refine (measurable_snd measurableSet_Ico).inter ?_
  have e : {q : Law × ℝ | ∀ m, m₀ ≤ m → (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))}
      = ⋂ m : ℕ, ⋂ _ : m₀ ≤ m, {q | (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))} := by
    ext q; simp
  change MeasurableSet {q : Law × ℝ | ∀ m, m₀ ≤ m → (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))}
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurable_digCell_mass a m measurableSet_Iic

variable {a η : ℝ}

/-- The mass of a short interval. -/
lemma decaySet_mass_le (ha : 1 < a) (m₀ : ℕ) (L : Law) {m : ℕ} (hm : m₀ ≤ m) {u v : ℝ}
    (huv : v ≤ u + (a⁻¹) ^ m) :
    (ofLaw L).real ({y | (L, y) ∈ decaySet a η m₀} ∩ Icc u v) ≤ 3 * (m + 1) * exp (-(η * m)) := by
  classical
  obtain ⟨hfin, hcard⟩ := card_cylinders_le ha m u
  set W := {w : List ℕ | (∃ u ∈ Ico (0 : ℝ) 1, digs a m u = w) ∧
      (closure (cyl a w) ∩ Icc u (u + (a⁻¹) ^ m)).Nonempty}
  set A := {y | (L, y) ∈ decaySet a η m₀} ∩ Icc u v with hA
  have hsub : A ⊆ ⋃ w ∈ hfin.toFinset, {y | y ∈ A ∧ digs a m y = w} := by
    intro y hy
    refine mem_iUnion₂.2 ⟨digs a m y, ?_, hy, rfl⟩
    rw [Finite.mem_toFinset]
    refine ⟨⟨y, hy.1.1, rfl⟩, y, subset_closure ?_, hy.2.1, hy.2.2.trans huv⟩
    exact ⟨hy.1.1, by rw [length_digs]⟩
  have h1 : ∀ w, (ofLaw L).real {y | y ∈ A ∧ digs a m y = w} ≤ exp (-(η * m)) := by
    intro w
    by_cases h : ({y | y ∈ A ∧ digs a m y = w}).Nonempty
    · obtain ⟨y, hy, rfl⟩ := h
      refine le_trans (measureReal_mono fun z hz => ?_) (hy.1.2 m hm)
      exact ⟨hz.1.1.1, hz.2⟩
    · rw [not_nonempty_iff_eq_empty.1 h, measureReal_empty]; positivity
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => h1 w).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)
  rw [← ncard_eq_toFinset_card _ hfin]
  exact_mod_cast hcard

/-- **Hölder regularity.** -/
theorem decaySet_holder (ha : 1 < a) (hη : 0 < η) (m₀ : ℕ) : ∃ C : ℝ, ∀ (L : Law) (u v : ℝ), u ≤ v →
    (ofLaw L).real ({y | (L, y) ∈ decaySet a η m₀} ∩ Icc u v) ≤ C * (v - u) ^ (η / (2 * log a)) := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < log a := log_pos ha
  set σ := η / (2 * log a) with hσ
  have hσ0 : 0 < σ := by positivity
  have hpow : ∀ m : ℕ, ((a⁻¹) ^ m) ^ σ = exp (-(η * m / 2)) := by
    intro m
    rw [rpow_def_of_pos (by positivity), log_pow, log_inv, hσ]
    congr 1; field_simp
  set K := 1 + 2 / η with hK
  have hK0 : 0 < K := by positivity
  have hmass : ∀ (L : Law) (m : ℕ), m₀ ≤ m → ∀ u v : ℝ, v ≤ u + (a⁻¹) ^ m →
      (ofLaw L).real ({y | (L, y) ∈ decaySet a η m₀} ∩ Icc u v) ≤ 3 * K * ((a⁻¹) ^ m) ^ σ := by
    intro L m hm u v huv
    refine (decaySet_mass_le ha m₀ L hm huv).trans ?_
    have h1 : (m : ℝ) + 1 ≤ K * exp (η * m / 2) := by
      have h2 := add_one_le_exp (η * m / 2)
      have h3 : 1 ≤ exp (η * m / 2) := one_le_exp (by positivity)
      have h4 : (m : ℝ) = 2 / η * (η * m / 2) := by field_simp
      have h5 : 2 / η * (η * m / 2) ≤ 2 / η * exp (η * m / 2) := by gcongr; linarith
      rw [hK, add_mul, one_mul]; linarith
    have h6 : exp (-(η * m)) = exp (-(η * m / 2)) * exp (-(η * m / 2)) := by
      rw [← exp_add]; congr 1; ring
    have h7 : exp (η * m / 2) * exp (-(η * m / 2)) = 1 := by rw [← exp_add]; simp
    rw [hpow, h6]
    calc 3 * ((m : ℝ) + 1) * (exp (-(η * m / 2)) * exp (-(η * m / 2)))
        ≤ 3 * (K * exp (η * m / 2)) * (exp (-(η * m / 2)) * exp (-(η * m / 2))) := by gcongr
      _ = 3 * K * exp (-(η * m / 2)) * (exp (η * m / 2) * exp (-(η * m / 2))) := by ring
      _ = _ := by rw [h7, mul_one]
  refine ⟨3 * K * a ^ σ + (a ^ m₀) ^ σ, fun L u v huv => ?_⟩
  have hai : 0 < a⁻¹ := by positivity
  have hai1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  rcases huv.eq_or_lt with rfl | huv
  · rw [sub_self, zero_rpow hσ0.ne', mul_zero]
    have h1 : Tendsto (fun m : ℕ => 3 * K * ((a⁻¹) ^ m) ^ σ) atTop (𝓝 (3 * K * 0 ^ σ)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hai.le hai1).rpow_const (Or.inr hσ0.le)).const_mul _
    rw [zero_rpow hσ0.ne', mul_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact hmass L m hm u u (by have := pow_pos hai m; linarith)
  · have hd : 0 < v - u := by linarith
    rcases le_or_gt ((a⁻¹) ^ m₀) (v - u) with h | h
    · have h1 : 1 ≤ (a ^ m₀) ^ σ * (v - u) ^ σ := by
        rw [← mul_rpow (by positivity) hd.le]
        refine one_le_rpow ?_ hσ0.le
        have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a ^ m₀)
        rwa [← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow] at this
      have h2 : 0 ≤ 3 * K * a ^ σ * (v - u) ^ σ := by positivity
      rw [add_mul]
      exact measureReal_le_one.trans (by linarith)
    · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hd
        (h.le.trans (pow_le_one₀ hai.le hai1.le)) hai hai1
      have hm : m₀ ≤ m := by
        have := (pow_lt_pow_iff_right_of_lt_one₀ hai hai1).1 (hm1.trans h)
        omega
      refine (hmass L m hm u v (by linarith)).trans ?_
      have h3 : ((a⁻¹) ^ m) ^ σ ≤ a ^ σ * (v - u) ^ σ := by
        rw [← mul_rpow ha0.le hd.le]
        refine rpow_le_rpow (by positivity) ?_ hσ0.le
        rw [pow_succ] at hm1
        have := mul_lt_mul_of_pos_left hm1 ha0
        have e : a * ((a⁻¹) ^ m * a⁻¹) = (a⁻¹) ^ m := by field_simp
        linarith
      have h4 : 0 ≤ (a ^ m₀) ^ σ * (v - u) ^ σ := by positivity
      calc 3 * K * ((a⁻¹) ^ m) ^ σ ≤ 3 * K * (a ^ σ * (v - u) ^ σ) := by gcongr
        _ ≤ _ := by rw [add_mul]; linarith

/-- The sets of decay exhaust almost all pairs. -/
lemma exists_decaySet {ρ : Measure (Law × ℝ)} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ q ∂ρ, q.2 ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ m : ℕ in atTop, (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m)))
    {ε : ℝ} (hε : 0 < ε) : ∃ m₀, ρ.real (decaySet a η m₀)ᶜ ≤ ε := by
  have h1 : Tendsto (fun m₀ => ρ (decaySet a η m₀)ᶜ) atTop (𝓝 (ρ (⋂ m₀, (decaySet a η m₀)ᶜ))) := by
    refine tendsto_measure_iInter_atTop (fun m => (measurableSet_decaySet a η m).compl.nullMeasurableSet)
      ?_ ⟨0, measure_ne_top _ _⟩
    intro m m' hmm
    refine compl_subset_compl.2 fun q hq => ⟨hq.1, fun n hn => hq.2 n (hmm.trans hn)⟩
  have h2 : ρ (⋂ m₀ : ℕ, (decaySet a η m₀)ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with q hq hq'
    obtain ⟨m₀, hm⟩ := eventually_atTop.1 hq.2
    exact mem_iInter.1 hq' m₀ ⟨hq.1, hm⟩
  rw [h2] at h1
  obtain ⟨m₀, hm⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨m₀, by rw [measureReal_def]; exact (ENNReal.toReal_lt_of_lt_ofReal hm).le⟩

/-- Decay on cylinders excludes atoms. -/
lemma atomless_of_decay (hη : 0 < η) {L : Law}
    (h : ∀ᵐ y ∂(ofLaw L), y ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ m : ℕ in atTop,
      (ofLaw L).real (digCell a m y) ≤ exp (-(η * m))) : NullSingletonClass (ofLaw L) := by
  refine ⟨fun y => ?_⟩
  by_contra h0
  have hy : y ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ m : ℕ in atTop, (ofLaw L).real (digCell a m y) ≤ exp (-(η * m)) := by
    by_contra h1
    exact h0 (measure_mono_null (singleton_subset_iff.2 h1) h)
  have h2 : Tendsto (fun m : ℕ => exp (-(η * m))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
  have h3 : (ofLaw L).real {y} ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [hy.2] with m hm
    exact (measureReal_mono (s₂ := digCell a m y) (singleton_subset_iff.2 ⟨hy.1, rfl⟩)).trans hm
  have h4 := le_antisymm h3 measureReal_nonneg
  exact h0 ((measureReal_eq_zero_iff).1 h4)

end NormalityBeyondPisot
