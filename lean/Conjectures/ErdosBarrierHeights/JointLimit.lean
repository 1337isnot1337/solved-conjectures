module

public import Conjectures.ErdosBarrierHeights.Comparison

/-!
# The joint limit law on the arithmetic window

The scaled heights, their locations and the crossing count, for `n` uniform between `√X` and `X`.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory PomeranceSarkozy
open scoped Topology NNReal ENNReal ArithmeticFunction.Omega ArithmeticFunction.omega

/-- The centered Gaussian law with variance `π ^ (-1/2)`. -/
noncomputable def crossingLaw : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (1 / √Real.pi)), inferInstance⟩

/-- Sends `((g, e), z)` to `(g, e, g, e, z)`. -/
def spread (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ := (p.1.1, p.1.2, p.1.1, p.1.2, p.2)

/-- The limit law in (1): the law of `(G, E, G, E, Z)` for independent `G`, `E`, `Z`. -/
noncomputable def barrierLimitLaw : ProbabilityMeasure (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  (heightLaw.prod crossingLaw).map spread

/-- `ω` as a real function. -/
def omegaReal (m : ℕ) : ℝ := (ω m : ℕ)

/-- `Ω` as a real function. -/
def bigOmegaReal (m : ℕ) : ℝ := (Ω m : ℕ)

/-- Erdős, Pomerance and Sárközy's count `g(n) = #{m ≤ n : m + ω(m) > n}` over `m ≥ 1`. -/
def crossingCount (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun m => n < m + ω m).card

/-- The five normalized statistics in (1), with `L = log log X`. -/
noncomputable def barrierVector (X n : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let L := Real.log (Real.log X)
  ((barrierHeight omegaReal n - barrierCenter L) / barrierScale L,
    (barrierLoc omegaReal n : ℝ) / barrierScale L,
    (barrierHeight bigOmegaReal n - barrierCenter L) / barrierScale L,
    (barrierLoc bigOmegaReal n : ℝ) / barrierScale L,
    ((crossingCount n : ℝ) - L) / L ^ (1 / 4 : ℝ))

theorem crossingCount_eq (n : ℕ) : crossingCount n = sourceG n := by
  unfold crossingCount sourceG
  simp only [omega_eq_distinct]

theorem continuous_spread : Continuous spread := by unfold spread; fun_prop

theorem band_div_tendsto :
    Tendsto (fun X => ((2 * psBandWidth X : ℕ) : ℝ) / barrierScale (psL X)) atTop (𝓝 0) := by
  have h1 := log_pow_div_scale_tendsto psL_tendsto 2
  have h2 := tendsto_inv_atTop_zero.comp (barrierScale_tendsto psL_tendsto)
  have h3 := (h1.add h2).const_mul 2
  simp only [add_zero, mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [psL_tendsto.eventually_gt_atTop 0] with X hL
    have := barrierScale_pos hL
    positivity
  · filter_upwards [psL_tendsto.eventually_gt_atTop 0] with X hL
    have := barrierScale_pos hL
    have h4 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log (psL X)))).le
    simp only [Function.comp]
    rw [← one_div, ← add_div, ← mul_div_assoc]
    push_cast
    unfold psBandWidth
    gcongr

theorem psH_ge : ∀ᶠ X in atTop, psL X ≤ psH X := by
  filter_upwards [psL_tendsto.eventually_ge_atTop 1] with X hL
  have := Nat.lt_floor_add_one (10 * psL X)
  unfold psH
  linarith

/-- The Poisson comparison for the winner and the truncated crossing count. -/
theorem window_model_tendsto :
    Tendsto (fun X => (sourceWindowSample X).map (fun n =>
      (winnerStat _ (2 * psBandWidth X) (psL X) (sourceOffsetCountVector (psOffsets X) (psPrimes X) n),
        (crossing _ (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) - (psL X - 1)) /
          psL X ^ (1 / 4 : ℝ)))) atTop (𝓝 (heightLaw.prod crossingLaw)) := by
  have hm := model_joint_tendsto (D := psH) psL_tendsto psRate_approx psH_ge band_div_tendsto
    (fun X => psL X - 1) (fun X => psL X ^ (1 / 4 : ℝ)) growing_model_threshold_gaussian
  refine weak_of_event_error hm fun A hA => ?_
  have hc := growing_arithmetic_poisson_event fun X => (fun y : ↥(psOffsets X) → ℕ =>
      (winnerStat _ (2 * psBandWidth X) (psL X) y,
        (crossing _ y - (psL X - 1)) / psL X ^ (1 / 4 : ℝ))) ⁻¹' A
  refine hc.congr' ?_
  filter_upwards [psWindowStart_gt] with X hX
  have h1 := sourceWindowSample_offsetCount_event X (psOffsets X) (psPrimes X)
    (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun h hh => ((Finset.mem_Icc.1 hh).2).trans_lt hX.2)
    ((fun y : ↥(psOffsets X) → ℕ => (winnerStat _ (2 * psBandWidth X) (psL X) y,
        (crossing _ y - (psL X - 1)) / psL X ^ (1 / 4 : ℝ))) ⁻¹' A)
  rw [← h1]
  congr 1
  · rw [measureReal_def, measureReal_def]
    congr 1
    exact (Measure.map_apply Measurable.of_discrete hA).symm
  · rw [measureReal_def, measureReal_def]
    congr 1
    exact (Measure.map_apply Measurable.of_discrete hA).symm

/-- An event of vanishing probability in the Poisson model also vanishes on the window. -/
theorem window_event_tendsto {A : (X : ℕ) → Set (↥(psOffsets X) → ℕ)}
    (hA : Tendsto (fun X => (poissonRow (psOffsets X) (psRate X) : Measure _) (A X)) atTop (𝓝 0)) :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | sourceOffsetCountVector (psOffsets X) (psPrimes X) n ∈ A X}) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
  have h2 := (growing_arithmetic_poisson_event A).add h1
  simp only [ENNReal.toReal_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [psWindowStart_gt] with X hX
  have h3 := sourceWindowSample_offsetCount_event X (psOffsets X) (psPrimes X)
    (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun h hh => ((Finset.mem_Icc.1 hh).2).trans_lt hX.2) (A X)
  change (sourceWindowSample X : Measure ℕ).real
    {n | sourceOffsetCountVector (psOffsets X) (psPrimes X) n ∈ A X} = _ at h3
  rw [h3]
  change _ - (poissonRow (psOffsets X) (psRate X) : Measure _).real (A X) +
    (poissonRow (psOffsets X) (psRate X) : Measure _).real (A X) = _
  ring

theorem window_undecided_tendsto :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | sourceOffsetCountVector (psOffsets X) (psPrimes X) n ∈
        (decided (psOffsets X) (2 * psBandWidth X))ᶜ}) atTop (𝓝 0) := by
  refine window_event_tendsto (undecided_tendsto (D := psH) psL_tendsto psRate_approx ?_
    band_div_tendsto)
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp psL_tendsto)
  filter_upwards [barrierScale_le_sqrt psL_tendsto, psL_tendsto.eventually_gt_atTop 0, psH_ge]
    with X h1 h0 h2
  have ha := barrierScale_pos h0
  rw [le_div_iff₀ ha]
  calc √(psL X) * barrierScale (psL X) ≤ √(psL X) * √(psL X) := by gcongr
    _ = psL X := Real.mul_self_sqrt h0.le
    _ ≤ _ := h2

theorem window_low_winner_tendsto :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real {n | (winner _ (2 * psBandWidth X)
      (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)).1 < 1}) atTop (𝓝 0) := by
  have h : Tendsto (fun X => (sourceWindowSample X : Measure ℕ) {n | (winner _ (2 * psBandWidth X)
      (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)).1 < 1}) atTop (𝓝 0) := by
    refine escape_tendsto sourceWindowSample (fun _ => .of_discrete) window_model_tendsto
      (F := fun M : ℕ => {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ -(M : ℝ)})
      (fun M => isClosed_le (by fun_prop) continuous_const) ?_ ?_ fun M => ?_
    · intro a b hab p hp
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
      have h2 : p.1.1 ≤ -(b : ℝ) := hp
      change p.1.1 ≤ -(a : ℝ)
      linarith
    · ext p
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨M, hM⟩ := exists_nat_gt (-p.1.1)
      exact ⟨M, fun h => by have h2 : p.1.1 ≤ -(M : ℝ) := h; linarith⟩
    · filter_upwards [barrierScale_le_sqrt psL_tendsto, psL_tendsto.eventually_gt_atTop 0,
        (Real.tendsto_sqrt_atTop.comp psL_tendsto).eventually_ge_atTop (M : ℝ),
        (barrierRoot_tendsto psL_tendsto).eventually_ge_atTop 0] with X h1 h0 h2 h3 n hn
      have ha := barrierScale_pos h0
      have hz : (winner (psOffsets X) (2 * psBandWidth X)
        (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)).1 = 0 := Nat.lt_one_iff.1 hn
      change (((winner (psOffsets X) (2 * psBandWidth X)
        (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)).1 : ℝ) -
          barrierCenter (psL X)) / barrierScale (psL X) ≤ -(M : ℝ)
      rw [hz, div_le_iff₀ ha]
      have h4 : (M : ℝ) * barrierScale (psL X) ≤ √(psL X) * √(psL X) := by
        simp only [Function.comp] at h2
        gcongr
      rw [Real.mul_self_sqrt h0.le] at h4
      have h5 : 0 ≤ √(psL X) * barrierRoot (psL X) := by positivity
      unfold barrierCenter
      push_cast
      linarith
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  exact h2

/-- Outside this set the Poisson winner determines both arithmetic heights. -/
def badSet (X : ℕ) : Set ℕ :=
  ((((({n | n ∉ Finset.Icc (psStart X) X} ∪
      {n | sourceOffsetCountVector (psOffsets X) (psPrimes X) n ∈
        (decided (psOffsets X) (2 * psBandWidth X))ᶜ}) ∪
      {n | (winner _ (2 * psBandWidth X)
        (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)).1 < 1}) ∪
      {n | ∃ h ∈ psOffsets X, h < n ∧
        restrictedPrimeCount (psPrimes X) (n - h) + psBandWidth X < distinctPrimeCount (n - h)}) ∪
      {n | ∃ h ∈ psOffsets X, h < n ∧ ω (n - h) + psBandWidth X < Ω (n - h)}) ∪
      {n | ∃ h ∈ Finset.Ioc (psH X) X, h < n ∧ h < Ω (n - h)})

theorem badSet_tendsto :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real (badSet X)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | n ∉ Finset.Icc (psStart X) X}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun X => ?_
    rw [sourceWindowSample_real]
    symm
    rw [div_eq_zero_iff]
    left
    rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    ext n
    simp [psStart]
  have h3 : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real {n | ∃ h ∈ psOffsets X,
      h < n ∧ restrictedPrimeCount (psPrimes X) (n - h) + psBandWidth X <
        distinctPrimeCount (n - h)}) atTop (𝓝 0) := by
    refine omitted_prime_event_tendsto.congr fun X => ?_
    rw [sourceWindowSample_real]
    unfold psLength psStart
    congr 2
    exact congrArg _ (Finset.filter_congr_decidable _ _ _).symm
  have h := ((((h0.add window_undecided_tendsto).add window_low_winner_tendsto).add h3).add
    excess_event_tendsto).add distant_event_tendsto
  simp only [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun X => ?_) h
  unfold badSet
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measureReal_union_le _ _

/-- Outside the exceptional set one index is the unique maximizer for both functions. -/
theorem unique_max_of_notMem_badSet {X n : ℕ} (hX : psH X < psStart X) (hn : n ∉ badSet X) :
    let q := winner (psOffsets X) (2 * psBandWidth X)
      (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)
    ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)), IsUniqueMaximizer f n q.2 ∧
      (q.1 : ℝ) ≤ f (n - q.2) - q.2 ∧ f (n - q.2) - q.2 ≤ q.1 + (2 * psBandWidth X : ℕ) := by
  intro q f hf
  simp only [badSet, mem_union, not_or, mem_ofPred_eq, mem_compl_iff, not_not, not_lt, not_exists,
    not_and] at hn
  obtain ⟨⟨⟨⟨⟨hnm, hdec⟩, hpos⟩, hom⟩, hex⟩, hfar⟩ := hn
  rw [Finset.mem_Icc] at hnm
  have hD : psH X < n := by omega
  have key : ∀ m : ℕ, omegaReal m ≤ f m ∧ f m ≤ bigOmegaReal m := by
    intro m
    have h1 : omegaReal m ≤ bigOmegaReal m := by
      unfold omegaReal bigOmegaReal
      rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
      exact_mod_cast (List.dedup_sublist _).length_le
    rcases hf with rfl | rfl
    · exact ⟨le_rfl, h1⟩
    · exact ⟨h1, le_rfl⟩
  refine unique_max_of_box (D := psH X) (winner_mem hdec) hpos hD (fun i => ?_) (fun i => ?_)
    fun j j1 j2 => ?_
  · refine le_trans ?_ (key _).1
    unfold omegaReal
    rw [omega_eq_distinct]
    exact_mod_cast restrictedPrimeCount_le _ _
  · refine (key _).2.trans ?_
    have hin : i.1 < n := (Finset.mem_Icc.1 i.2).2.trans_lt hD
    have h1 := hom i.1 i.2 hin
    have h2 := hex i.1 i.2 hin
    rw [omega_eq_distinct] at h2
    have h3 : Ω (n - i.1) ≤ restrictedPrimeCount (psPrimes X) (n - i.1) + 2 * psBandWidth X := by
      omega
    unfold bigOmegaReal
    change _ ≤ ((restrictedPrimeCount (psPrimes X) (n - i.1) : ℕ) : ℝ) + _
    exact_mod_cast h3
  · refine (key _).2.trans ?_
    unfold bigOmegaReal
    exact_mod_cast hfar j (Finset.mem_Ioc.2 ⟨j1, by omega⟩) j2

/-- The joint limit (1) for `n` uniform between `√X` and `X`. -/
theorem window_joint_tendsto :
    Tendsto (fun X => (sourceWindowSample X).map (barrierVector X)) atTop (𝓝 barrierLimitLaw) := by
  have h1 := ((ProbabilityMeasure.continuous_map continuous_spread).tendsto _).comp
    window_model_tendsto
  refine weak_of_perturbation sourceWindowSample (f := fun X n => spread
    (winnerStat _ (2 * psBandWidth X) (psL X) (sourceOffsetCountVector (psOffsets X) (psPrimes X) n),
      (crossing _ (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) - (psL X - 1)) /
        psL X ^ (1 / 4 : ℝ))) (fun _ => .of_discrete) (fun _ => .of_discrete) (h1.congr fun X => ?_)
    fun δ hδ => ?_
  · exact Subtype.ext (Measure.map_map continuous_spread.measurable .of_discrete)
  have h2 := badSet_tendsto.add (sourceTruncation_error_tendsto hδ)
  rw [add_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [psWindowStart_gt, psL_tendsto.eventually_gt_atTop 0,
    band_div_tendsto.eventually_le_const hδ] with X hX hL hband
  have ha := barrierScale_pos hL
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
  intro n hn
  by_contra hnot
  rw [mem_union, not_or] at hnot
  obtain ⟨hn1, hn2⟩ := hnot
  have hq := unique_max_of_notMem_badSet hX.2 hn1
  simp only at hq
  set q := winner (psOffsets X) (2 * psBandWidth X)
    (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) with hqdef
  rw [mem_ofPred_eq] at hn
  refine absurd hn (not_lt.2 ?_)
  have hcoord : ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)),
      dist (((q.1 : ℝ) - barrierCenter (psL X)) / barrierScale (psL X))
        ((barrierHeight f n - barrierCenter (psL X)) / barrierScale (psL X)) ≤ δ ∧
      dist ((q.2 : ℝ) / barrierScale (psL X)) ((barrierLoc f n : ℝ) / barrierScale (psL X)) ≤ δ := by
    intro f hf
    obtain ⟨hu, hl, hr⟩ := hq f hf
    obtain ⟨e1, e2⟩ := hu.eq
    rw [e1, e2, dist_self]
    refine ⟨?_, hδ.le⟩
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ha]
    refine le_trans ?_ hband
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have hlast : dist ((crossing _ (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) -
      (psL X - 1)) / psL X ^ (1 / 4 : ℝ))
      (((crossingCount n : ℝ) - psL X) / psL X ^ (1 / 4 : ℝ)) ≤ δ := by
    have hnm : psStart X ≤ n := by
      simp only [badSet, mem_union, not_or, mem_ofPred_eq, not_not] at hn1
      exact (Finset.mem_Icc.1 hn1.1.1.1.1.1).1
    have e1 := offsetThresholdStatistic_sourceOffsetCountVector (psPrimes X) n (psH X) (by omega)
    have e2 := offsetThresholdStatistic_cast (psOffsets X)
      (sourceOffsetCountVector (psOffsets X) (psPrimes X) n)
    rw [show offsetThresholdStatistic (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) = _
      from e1] at e2
    have hn2' : ¬ δ ≤ |sourceTruncationError X n / psL X ^ (1 / 4 : ℝ)| := hn2
    unfold sourceTruncationError at hn2'
    rw [e2] at hn2'
    rw [crossingCount_eq, dist_comm, Real.dist_eq, ← sub_div]
    refine le_trans (le_of_eq ?_) (not_le.1 hn2').le
    congr 2
    change _ - (thresholdVectorCount (psOffsets X) _ - _) = _
    ring
  have hw := hcoord omegaReal (by simp)
  have hW := hcoord bigOmegaReal (by simp)
  exact max_le hw.1 (max_le hw.2 (max_le hW.1 (max_le hW.2 hlast)))

end ErdosBarrierHeights
