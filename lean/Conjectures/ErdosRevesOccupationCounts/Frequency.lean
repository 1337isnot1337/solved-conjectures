import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # From a variance bound to the frequency of successful blocks (CRITERION §4)

Let `E_0, E_1, …` be events with probabilities `p_j`, put `A_J = p_0 + ⋯ + p_J` and let `N_J` count
the events among `E_0, …, E_J` that occur. CRITERION §4 proves:

* if `∑ p_j < ∞`, almost surely only finitely many `E_j` occur (first Borel–Cantelli lemma);
* if `∑ p_j = ∞` and `Var N_J ≤ C(1 + A_J)` for all `J`, then almost surely `N_J / A_J → 1`.

The variance hypothesis is the one obtained in CRITERION §3 (`Var N_J ≤ C(1 + A_J)`); the bound
`Var N_J ≤ C A_J` of §2 implies it. The proof follows §4: Chebyshev's inequality along the first
indices `J_k` with `A_{J_k} ≥ k²`, Borel–Cantelli, and a sandwich between consecutive `J_k`. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace ErdosRevesOccupationCounts

lemma indicator_one_nonneg {α : Type*} (s : Set α) (ω : α) : 0 ≤ s.indicator (1 : α → ℝ) ω :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) ω

lemma indicator_one_le {α : Type*} (s : Set α) (ω : α) : s.indicator (1 : α → ℝ) ω ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) ω

section Frequency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `p_j = P(E_j)`. -/
noncomputable def blockP (μ : Measure Ω) (E : ℕ → Set Ω) (j : ℕ) : ℝ := μ.real (E j)

/-- `A_J = p_0 + ⋯ + p_J`. -/
noncomputable def blockA (μ : Measure Ω) (E : ℕ → Set Ω) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), blockP μ E j

/-- `N_J = 1_{E_0} + ⋯ + 1_{E_J}`. -/
noncomputable def blockN (E : ℕ → Set Ω) (J : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range (J + 1), (E j).indicator 1 ω

variable {μ : Measure Ω} {E : ℕ → Set Ω}

lemma blockP_nonneg (j : ℕ) : 0 ≤ blockP μ E j := measureReal_nonneg

lemma blockA_mono : Monotone (blockA μ E) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => blockP_nonneg j

omit [MeasurableSpace Ω] in
lemma blockN_nonneg (J : ℕ) (ω : Ω) : 0 ≤ blockN E J ω :=
  sum_nonneg fun _ _ => indicator_one_nonneg _ ω

omit [MeasurableSpace Ω] in
lemma blockN_mono (ω : Ω) : Monotone fun J => blockN E J ω := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ =>
    indicator_one_nonneg _ ω

lemma blockN_measurable (hE : ∀ j, MeasurableSet (E j)) (J : ℕ) : Measurable (blockN E J) :=
  Finset.measurable_fun_sum _ fun j _ => measurable_one.indicator (hE j)

variable [IsProbabilityMeasure μ]

lemma blockP_le_one (j : ℕ) : blockP μ E j ≤ 1 := measureReal_le_one

lemma blockA_le (J : ℕ) : blockA μ E J ≤ J + 1 := by
  calc blockA μ E J ≤ ∑ _j ∈ range (J + 1), (1 : ℝ) := sum_le_sum fun j _ => blockP_le_one j
    _ = J + 1 := by simp

lemma blockN_memLp (hE : ∀ j, MeasurableSet (E j)) (J : ℕ) : MemLp (blockN E J) 2 μ := by
  refine MemLp.of_bound (blockN_measurable hE J).aestronglyMeasurable (J + 1) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (blockN_nonneg J ω)]
  calc blockN E J ω ≤ ∑ _j ∈ range (J + 1), (1 : ℝ) := sum_le_sum fun j _ => indicator_one_le _ ω
    _ = J + 1 := by simp

lemma integral_blockN (hE : ∀ j, MeasurableSet (E j)) (J : ℕ) :
    ∫ ω, blockN E J ω ∂μ = blockA μ E J := by
  unfold blockN blockA blockP
  rw [integral_finsetSum _ fun j _ =>
    (show Integrable ((E j).indicator 1) μ from (integrable_const (1 : ℝ)).indicator (hE j))]
  exact sum_congr rfl fun j _ => integral_indicator_one (hE j)

/-- **Block frequency theorem, convergent case**: if `∑ p_j < ∞`, almost surely only finitely many
of the events occur. -/
theorem block_frequency_summable (h : Summable (blockP μ E)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ E j := by
  apply ae_eventually_notMem
  have : ∀ j, μ (E j) = ENNReal.ofReal (blockP μ E j) := fun j =>
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => blockP_nonneg j) h]
  exact ENNReal.ofReal_ne_top

/-- The first indices `J_k` with `A_{J_k} ≥ (k+1)^2`, and their properties. -/
lemma exists_levels (hA : Tendsto (blockA μ E) atTop atTop) :
    ∃ K : ℕ → ℕ, Monotone K ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ blockA μ E (K k) ∧
      blockA μ E (K k) ≤ ((k : ℝ) + 1) ^ 2 + 1 := by
  have hex : ∀ k : ℕ, ∃ J, ((k : ℝ) + 1) ^ 2 ≤ blockA μ E J := fun k =>
    (hA.eventually_ge_atTop _).exists
  classical
  refine ⟨fun k => Nat.find (hex k), fun a b hab => Nat.find_mono fun J hJ => ?_, fun k => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hJ
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith
  · exact Nat.find_spec (hex k)
  · rcases Nat.eq_zero_or_pos (Nat.find (hex k)) with h0 | hpos
    · show blockA μ E (Nat.find (hex k)) ≤ _
      rw [h0]
      simp only [blockA, zero_add, range_one, sum_singleton]
      have := blockP_le_one (μ := μ) (E := E) 0
      nlinarith
    · have hlt := Nat.find_min (hex k) (show Nat.find (hex k) - 1 < Nat.find (hex k) by omega)
      have hlt' := not_le.1 hlt
      have e : Nat.find (hex k) = (Nat.find (hex k) - 1) + 1 := by omega
      show blockA μ E (Nat.find (hex k)) ≤ _
      rw [e, blockA, sum_range_succ, ← blockA]
      have := blockP_le_one (μ := μ) (E := E) (Nat.find (hex k) - 1 + 1)
      linarith

lemma tendsto_inv_succ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

lemma tendsto_inv_succ_sq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    tendsto_inv_succ.pow 2
  rw [zero_pow two_ne_zero] at h
  exact h.congr fun k => by rw [div_pow, one_pow]

/-- **Block frequency theorem, divergent case (CRITERION §4)**: if `∑ p_j = ∞` and
`Var N_J ≤ C(1 + A_J)` for every `J`, then almost surely `N_J / A_J → 1`. -/
theorem block_frequency_divergent (hE : ∀ j, MeasurableSet (E j)) (C : ℝ)
    (hvar : ∀ J, variance (blockN E J) μ ≤ C * (1 + blockA μ E J))
    (hdiv : ¬ Summable (blockP μ E)) :
    ∀ᵐ ω ∂μ, Tendsto (fun J => blockN E J ω / blockA μ E J) atTop (𝓝 1) := by
  have hA : Tendsto (blockA μ E) atTop atTop := by
    have := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => blockP_nonneg (μ := μ)
      (E := E) j)).1 hdiv
    exact this.comp (tendsto_add_atTop_nat 1)
  obtain ⟨K, hKmono, hK⟩ := exists_levels hA
  have hC : 0 ≤ C := by
    have h0 := (variance_nonneg (blockN E 0) μ).trans (hvar 0)
    have : 0 < 1 + blockA μ E 0 := by
      have := blockP_nonneg (μ := μ) (E := E) 0
      simp only [blockA, zero_add, range_one, sum_singleton]; linarith
    exact nonneg_of_mul_nonneg_left h0 this
  -- Chebyshev along `K k` for the precision `1/(m+1)`.
  let bad : ℕ → ℕ → Set Ω := fun m k =>
    {ω | blockA μ E (K k) / (m + 1) ≤ |blockN E (K k) ω - blockA μ E (K k)|}
  have hbad : ∀ m k, μ (bad m k) ≤ ENNReal.ofReal (2 * C * ((m : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) := by
    intro m k
    have ha1 : ((k : ℝ) + 1) ^ 2 ≤ blockA μ E (K k) := (hK k).1
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hapos : 0 < blockA μ E (K k) := by linarith
    have hc : 0 < blockA μ E (K k) / (m + 1) := by positivity
    have h := meas_ge_le_variance_div_sq (blockN_memLp (μ := μ) hE (K k)) hc
    rw [integral_blockN hE] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    set a := blockA μ E (K k)
    have hv := hvar (K k)
    rw [div_le_iff₀ (by positivity)]
    calc variance (blockN E (K k)) μ ≤ C * (1 + a) := hv
      _ ≤ 2 * C * ((m : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) * (a / (m + 1)) ^ 2 := by
        rw [div_pow, show 2 * C * ((m : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) * (a ^ 2 / (↑m + 1) ^ 2)
          = 2 * C * a * (a / ((k : ℝ) + 1) ^ 2) by field_simp]
        have h1 : 1 ≤ a / ((k : ℝ) + 1) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 + a ≤ 2 * a := by linarith
        calc C * (1 + a) ≤ C * (2 * a) := mul_le_mul_of_nonneg_left h2 hC
          _ = 2 * C * a * 1 := by ring
          _ ≤ 2 * C * a * (a / ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum : ∀ m : ℕ, ∑' k, μ (bad m k) ≠ ∞ := by
    intro m
    have hs : Summable fun k : ℕ => 2 * C * ((m : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa [Nat.cast_add, Nat.cast_one] using this
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hbad m))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k in atTop, ω ∉ bad m k :=
    ae_all_iff.2 fun m => ae_eventually_notMem (hsum m)
  filter_upwards [hae] with ω hω
  -- The ratio along the levels tends to one.
  have hR : Tendsto (fun k => blockN E (K k) ω / blockA μ E (K k)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hω m)
    refine ⟨k0, fun k hk => ?_⟩
    have hnot : ¬ (blockA μ E (K k) / (m + 1) ≤ |blockN E (K k) ω - blockA μ E (K k)|) := hk0 k hk
    rw [not_le] at hnot
    have hapos : 0 < blockA μ E (K k) := by
      have := (hK k).1; have : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      linarith
    rw [Real.dist_eq, div_sub_one hapos.ne', abs_div, abs_of_pos hapos, div_lt_iff₀ hapos]
    calc |blockN E (K k) ω - blockA μ E (K k)| < blockA μ E (K k) / (m + 1) := hnot
      _ = 1 / ((m : ℝ) + 1) * blockA μ E (K k) := by ring
      _ ≤ ε * blockA μ E (K k) := mul_le_mul_of_nonneg_right hm.le hapos.le
  -- `A_{K k} / (k+1)^2 → 1`.
  have hnorm : Tendsto (fun k => blockA μ E (K k) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
    have hup : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_inv_succ_sq.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
      (fun k => ?_)
    · have : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      rw [le_div_iff₀ this, one_mul]; exact (hK k).1
    · have : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ this, add_mul, one_mul, one_div, inv_mul_cancel₀ this.ne']
      exact (hK k).2
  have hsq : Tendsto (fun k : ℕ => ((k : ℝ) + 1 + 1) ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_inv_succ.const_add 1).pow 2
    rw [add_zero, one_pow] at h
    refine h.congr fun k => ?_
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
  have hnorm1 : Tendsto (fun k => blockA μ E (K (k + 1)) / ((k : ℝ) + 1 + 1) ^ 2) atTop (𝓝 1) := by
    have := hnorm.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
  have hratio : Tendsto (fun k => blockA μ E (K (k + 1)) / blockA μ E (K k)) atTop (𝓝 1) := by
    have h := (hnorm1.mul hsq).div hnorm one_ne_zero
    simp only [mul_one, div_one] at h
    refine h.congr fun k => ?_
    simp only [Pi.div_apply]
    have h1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((k : ℝ) + 1 + 1) ^ 2 := by positivity
    field_simp
  have hratio' : Tendsto (fun k => blockA μ E (K k) / blockA μ E (K (k + 1))) atTop (𝓝 1) := by
    have := hratio.inv₀ one_ne_zero
    simp only [inv_one] at this
    exact this.congr fun k => by rw [inv_div]
  have hlow : Tendsto (fun k => blockN E (K k) ω / blockA μ E (K k) *
      (blockA μ E (K k) / blockA μ E (K (k + 1)))) atTop (𝓝 1) := by
    simpa using hR.mul hratio'
  have hupp : Tendsto (fun k => blockN E (K (k + 1)) ω / blockA μ E (K (k + 1)) *
      (blockA μ E (K (k + 1)) / blockA μ E (K k))) atTop (𝓝 1) := by
    simpa using (hR.comp (tendsto_add_atTop_nat 1)).mul hratio
  -- The index of the level below `J`.
  classical
  let κ : ℕ → ℕ := fun J => Nat.findGreatest (fun k => K k ≤ J) (J + 1)
  have hApos : ∀ k, 0 < blockA μ E (K k) := fun k => by
    have := (hK k).1; have : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hbound : ∀ J k, K k ≤ J → k ≤ J + 1 := by
    intro J k hk
    have h1 := (hK k).1
    have h2 := blockA_mono (μ := μ) (E := E) hk
    have h3 := blockA_le (μ := μ) (E := E) J
    have : ((k : ℝ) + 1) ^ 2 ≤ J + 1 := by linarith
    have : (k : ℝ) ≤ J + 1 := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hκ1 : ∀ J, K 0 ≤ J → K (κ J) ≤ J := fun J hJ =>
    Nat.findGreatest_spec (P := fun k => K k ≤ J) (Nat.zero_le _) hJ
  have hκ2 : ∀ J, K 0 ≤ J → J < K (κ J + 1) := by
    intro J hJ
    by_contra hcon
    rw [not_lt] at hcon
    have := hbound J _ hcon
    have hle : κ J ≤ J + 1 := Nat.findGreatest_le _
    have heq : κ J + 1 ≤ J + 1 := by omega
    exact Nat.findGreatest_is_greatest (P := fun k => K k ≤ J) (Nat.lt_succ_self _) heq hcon
  have hκ : Tendsto κ atTop atTop := by
    rw [tendsto_atTop]
    intro k0
    filter_upwards [eventually_ge_atTop (K k0)] with J hJ
    exact Nat.le_findGreatest (hbound J k0 hJ) hJ
  have hlowJ := hlow.comp hκ
  have huppJ := hupp.comp hκ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowJ huppJ ?_ ?_
  · filter_upwards [eventually_ge_atTop (K 0)] with J hJ
    simp only [Function.comp_apply]
    set k := κ J
    have h1 := hκ1 J hJ
    have h2 := hκ2 J hJ
    have hA1 := hApos k
    have hA2 := hApos (k + 1)
    have hAJ : blockA μ E (K k) ≤ blockA μ E J := blockA_mono h1
    have hAJ' : blockA μ E J ≤ blockA μ E (K (k + 1)) := blockA_mono h2.le
    have hNJ : blockN E (K k) ω ≤ blockN E J ω := blockN_mono ω h1
    rw [div_mul_div_cancel₀ hA1.ne']
    exact div_le_div₀ (blockN_nonneg _ ω) hNJ (by linarith) hAJ'
  · filter_upwards [eventually_ge_atTop (K 0)] with J hJ
    simp only [Function.comp_apply]
    set k := κ J
    have h1 := hκ1 J hJ
    have h2 := hκ2 J hJ
    have hA1 := hApos k
    have hA2 := hApos (k + 1)
    have hAJ : blockA μ E (K k) ≤ blockA μ E J := blockA_mono h1
    have hNJ : blockN E J ω ≤ blockN E (K (k + 1)) ω := blockN_mono ω h2.le
    rw [div_mul_div_cancel₀ hA2.ne']
    exact div_le_div₀ (blockN_nonneg _ ω) hNJ hA1 hAJ

/-- **Block frequency theorem (CRITERION §1, proved in §4)**, assuming the variance bound of §§2–3. -/
theorem block_frequency (hE : ∀ j, MeasurableSet (E j)) (C : ℝ)
    (hvar : ∀ J, variance (blockN E J) μ ≤ C * (1 + blockA μ E J)) :
    (Summable (blockP μ E) → ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ E j) ∧
    (¬ Summable (blockP μ E) →
      ∀ᵐ ω ∂μ, Tendsto (fun J => blockN E J ω / blockA μ E J) atTop (𝓝 1)) :=
  ⟨block_frequency_summable, block_frequency_divergent hE C hvar⟩

end Frequency

end ErdosRevesOccupationCounts
