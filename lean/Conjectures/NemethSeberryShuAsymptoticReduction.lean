import Conjectures.NemethSeberryShuProfile

/-! The two separately stated inputs to the permanent counting argument. -/

open Filter Finset
open scoped Topology

namespace NemethSeberryShu

private noncomputable def samplingError (p : ℕ) : ℝ :=
  12 * (Real.sqrt ((p : ℝ) * Real.log p) / p)

private theorem samplingError_tendsto : Tendsto samplingError atTop (𝓝 0) := by
  have hlog : Tendsto (fun p : ℝ => Real.log p / p) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := ((Real.continuous_sqrt.tendsto 0).comp
    (hlog.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _))).const_mul 12
  rw [Real.sqrt_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp'
  dsimp [Function.comp_def, samplingError]
  rw [Real.sqrt_div hl, Real.sqrt_mul (by positivity : 0 ≤ (p : ℝ))]
  have hroot : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))]

private theorem sample_centered_fourier (q : Nat.Primes) (hq : 2 < q.val)
    (k : ℕ) (hkq : k ≤ q.val) (hd : 1 / 3 ≤ (k : ℝ) / q.val) {a : ℝ}
    (ha : ∀ i : ZMod q.val, inclusionProbability ((k : ℝ) / q.val) a i ∈ Set.Icc 0 1) :
    ∃ S : Finset (ZMod q.val), S.card = k ∧
      ‖centeredFourier S 1 - ((a / ((k : ℝ) / q.val) : ℝ) : ℂ)‖ ≤
        samplingError q.val ∧
      ∀ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ≤ samplingError q.val := by
  let p := q.val
  have : Fact p.Prime := ⟨q.property⟩
  obtain ⟨S, hS, he⟩ := exact_row_fourier_sampling_of_admissible k hkq ha
  have hp : 0 < (p : ℝ) := by exact_mod_cast q.property.pos
  have hk : 0 < (k : ℝ) := by
    have hh := (le_div_iff₀ hp).1 hd
    linarith
  have hpk : (p : ℝ) ≤ 3 * (k : ℝ) := by
    have hh := (le_div_iff₀ hp).1 hd
    linarith
  have hn1 : (-1 : ZMod p) ≠ 1 := by
    rw [ne_eq, ZMod.neg_one_eq_one_iff]
    omega
  have h1 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he' (l : ZMod p) :
      ‖(k : ℂ)⁻¹ * (supportFourier S l -
        inclusionFourier ((k : ℝ) / p) a l)‖ ≤ samplingError p := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    have hroot := Real.sqrt_nonneg ((p : ℝ) * Real.log p)
    have hle : 4 * Real.sqrt ((p : ℝ) * Real.log p) / (k : ℝ) ≤ samplingError p := by
      unfold samplingError
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hk hp).2
      nlinarith [mul_nonneg hroot (sub_nonneg.mpr hpk)]
    exact (div_le_div_of_nonneg_right (he l) hk.le).trans hle
  refine ⟨S, hS, ?_, ?_⟩
  · have hpeak : inclusionFourier ((k : ℝ) / p) a (1 : ZMod p) = (a : ℂ) * (p : ℂ) := by
      unfold inclusionFourier
      rw [inclusionProbability_fourier]
      have hsum : (1 : ZMod p) + 1 ≠ 0 := fun h =>
        hn1 (eq_neg_of_add_eq_zero_left h).symm
      simp [h1, hsum]
    have he₁ := he' 1
    rw [hpeak, mul_sub] at he₁
    have hscale : (k : ℂ)⁻¹ * ((a : ℂ) * (p : ℂ)) =
        ((a / ((k : ℝ) / p) : ℝ) : ℂ) := by
      push_cast
      field_simp
    simpa only [centeredFourier, ite_eq_right h1, hS, hscale] using he₁
  · intro l hl
    by_cases hz : l = 0
    · simp [centeredFourier, hz]
      unfold samplingError
      positivity
    have hne : l ≠ -1 ∧ l ≠ 1 := by
      simpa [bulkFrequencies] using hl
    have hadd : l + 1 ≠ 0 := fun h => hne.1 (eq_neg_of_add_eq_zero_left h)
    have hsub : l - 1 ≠ 0 := sub_ne_zero.mpr hne.2
    have hbulk : inclusionFourier ((k : ℝ) / p) a l = 0 := by
      unfold inclusionFourier
      rw [inclusionProbability_fourier]
      simp [hz, hadd, hsub]
    simpa only [hbulk, sub_zero, centeredFourier, ite_eq_right hz, hS] using he' l

private theorem two_peaks_distinct (q : Nat.Primes) (hq : 2 < q.val) :
    (1 : ZMod q.val) ≠ -1 := by
  intro h
  rcases ZMod.neg_one_eq_one_iff.mp h.symm with h | h <;> omega

/-- The Fourier construction and determinant analysis supply the full uniform
logarithmic profile for the determinant itself. -/
theorem uniform_logDeterminant_profile_of_admissible :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ (k : ℕ), k ≤ q.val → 1 / 3 ≤ (k : ℝ) / q.val →
      ∀ (a : ℝ), a / ((k : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) →
        (∀ i : ZMod q.val, inclusionProbability ((k : ℝ) / q.val) a i ∈ Set.Icc 0 1) →
        ∃ S : Finset (ZMod q.val), S.card = k ∧
          (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
          |logDeterminantCorrection S - permanentLogProfile ((k : ℝ) / q.val) a| ≤ η := by
  intro η hη
  have hε : 0 < min (1 / 4 : ℝ) (η / 2) := lt_min (by norm_num) (by linarith)
  have hev := samplingError_tendsto.eventually (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 3, fun q hq k hk hρ a ht hprob => ?_⟩
  have hq3 : 2 < q.val := (le_max_right N 3).trans hq
  have he : samplingError q.val < min (1 / 4 : ℝ) (η / 2) := hN _ ((le_max_left N 3).trans hq)
  have he4 := (lt_min_iff.mp he).1
  have heη := (lt_min_iff.mp he).2
  have he0 : 0 ≤ samplingError q.val := by unfold samplingError; positivity
  obtain ⟨S, hS, hex, hbulk⟩ := sample_centered_fourier q hq3 k hk hρ hprob
  have hρ0 : 0 < (k : ℝ) / q.val := by linarith
  let t := a / ((k : ℝ) / q.val)
  have ht0 : 0 ≤ t := ht.1
  have ht4 : t ≤ 1 / 4 := ht.2
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_nonneg ht0]
  have hex' : |‖centeredFourier S 1‖ - t| ≤ samplingError q.val := by
    simpa only [hnorm] using (abs_norm_sub_norm_le (centeredFourier S 1) (t : ℂ)).trans hex
  have hpeak : ‖centeredFourier S 1‖ ≤ 1 / 2 := by
    linarith [(abs_le.mp hex').2]
  have hspectral (l : ZMod q.val) : ‖centeredFourier S l‖ ≤ 1 / 2 := by
    by_cases h1 : l = 1
    · simpa [h1] using hpeak
    by_cases hn : l = -1
    · simpa [hn, centeredFourier_neg] using hpeak
    exact (hbulk l (by simp [bulkFrequencies, hn, h1])).trans (by linarith)
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hS]
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hρ0
  have hsum := centeredFourier_parseval hne
  rw [hS] at hsum
  have hsum' : ∑ l : ZMod q.val, ‖centeredFourier S l‖ ^ 2 ≤ 2 := by
    rw [hsum, ← inv_div]
    have h := (inv_le_comm₀ hρ0 (by norm_num : (0 : ℝ) < 3)).2
      (by norm_num; exact hρ)
    linarith
  have hB : (∑ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ^ 4) ≤
      2 * samplingError q.val ^ 2 := by
    calc
      _ ≤ ∑ l ∈ bulkFrequencies q.val,
          samplingError q.val ^ 2 * ‖centeredFourier S l‖ ^ 2 := by
        apply sum_le_sum
        intro l hl
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbulk l hl) 2)
          (sq_nonneg _)
      _ ≤ ∑ l : ZMod q.val, samplingError q.val ^ 2 * ‖centeredFourier S l‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by rw [← mul_sum, mul_comm 2]; gcongr
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hpeakerr : |‖centeredFourier S 1‖ ^ 2 - t ^ 2| ≤ samplingError q.val := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) ht0)]
    rw [mul_comm]
    exact (mul_le_mul hex' (show ‖centeredFourier S 1‖ + t ≤ 1 by linarith)
      (add_nonneg (norm_nonneg _) ht0) he0).trans_eq (mul_one _)
  have hprofile := logDeterminantCorrection_profile hne (two_peaks_distinct q hq3)
    (by simpa only [hS] using ht2) hspectral
  rw [hS] at hprofile
  refine ⟨S, hS, hspectral, hprofile.trans ?_⟩
  change |‖centeredFourier S 1‖ ^ 2 - t ^ 2| + _ ≤ _
  nlinarith [mul_nonneg he0 (show 0 ≤ 1 / 2 - samplingError q.val by linarith)]

/-- The uniform determinant profile for all row sums and amplitudes of the original proof. -/
theorem uniform_logDeterminant_profile :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
        ∃ S : Finset (ZMod q.val), S.card = k.val ∧
          (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
          |logDeterminantCorrection S -
            permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ η := by
  intro η hη
  obtain ⟨N, hN⟩ := uniform_logDeterminant_profile_of_admissible η hη
  refine ⟨N, fun q hq k a ha => ?_⟩
  have hρ := density_mem_denseRowInterval q.property.pos k.property
  have hρ0 : 0 < (k.val : ℝ) / q.val := by linarith [hρ.1]
  have ht : a / ((k.val : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) :=
    ⟨div_nonneg (by linarith [ha.1]) hρ0.le,
      (div_le_iff₀ hρ0).2 (by linarith [ha.2, hρ.1])⟩
  refine hN q hq k.val (denseRowSums_lt q.property.two_le k.property).le hρ.1 a ht
    (fun i => ?_)
  have hb := inclusionProbability_bounds hρ.1 hρ.2 ha.1 ha.2 i
  exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 6).trans hb.1, hb.2.trans (by norm_num)⟩

/-- The uniform McCullagh–Divoux–Wang input restricted to the Fourier-diagonalized
dense binary circulants. It is stated as a proposition to be proved. -/
def UniformLogPermanentDeterminant : Prop :=
  ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ (k : denseRowSums q.val) (S : Finset (ZMod q.val)), S.card = k.val →
      (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
      |normalizedLogPermanent k.val S - logDeterminantCorrection S| ≤ η

theorem uniformLogProfile_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    UniformLogProfileApproximation := by
  intro η hη
  obtain ⟨N₁, h₁⟩ := uniform_logDeterminant_profile (η / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := h (η / 2) (by positivity)
  refine ⟨max N₁ N₂, fun q hq k a ha => ?_⟩
  obtain ⟨S, hc, hs, he⟩ := h₁ q ((le_max_left ..).trans hq) k a ha
  have hd := h₂ q ((le_max_right ..).trans hq) k S hc hs
  exact ⟨S, hc, (abs_sub_le _ (logDeterminantCorrection S) _).trans (by linarith)⟩

theorem eventually_superlinear_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q :=
  eventually_superlinear_of_dense_families
    (dense_families_of_uniform_log_profile (uniformLogProfile_of_permanentDeterminant h))

/-- The precise original disproof follows from the single analytic input. -/
theorem no_eventual_linear_bound_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val → primePermanentCount q ≤ B * q.val :=
  no_eventual_linear_bound_of_uniform_log_profile (uniformLogProfile_of_permanentDeterminant h)

/-- The quantitative Fourier construction required by the written refinement. -/
def QuantitativeFourierProfiles : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
      ∃ S : Finset (ZMod q.val), S.card = k.val ∧
        (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
        |‖centeredFourier S 1‖ ^ 2 - (a / ((k.val : ℝ) / q.val)) ^ 2| +
          (∑ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ^ 4) ≤ C / q.val

/-- The rate of the uniform permanent approximation used in the refinement. -/
def QuantitativeLogPermanentDeterminant : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ (k : denseRowSums q.val) (S : Finset (ZMod q.val)), S.card = k.val →
      (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
      |normalizedLogPermanent k.val S - logDeterminantCorrection S| ≤ C / q.val

theorem quantitativeLogProfile_of_fourier_and_permanentDeterminant
    (hF : QuantitativeFourierProfiles) (hP : QuantitativeLogPermanentDeterminant) :
    QuantitativeLogProfileApproximation := by
  obtain ⟨C, hC, N, hN⟩ := hF
  obtain ⟨D, hD, M, hM⟩ := hP
  refine ⟨C + D, add_pos hC hD, max (max N M) 3, fun q hq k a ha => ?_⟩
  have hq3 : 2 < q.val := (le_max_right (max N M) 3).trans hq
  have hqNM : max N M ≤ q.val := (le_max_left (max N M) 3).trans hq
  obtain ⟨S, hc, hs, he⟩ := hN q ((le_max_left N M).trans hqNM) k a ha
  have hp := hM q ((le_max_right N M).trans hqNM) k S hc hs
  have hρ := density_mem_denseRowInterval q.property.pos k.property
  have hρ0 : 0 < (k.val : ℝ) / q.val := lt_of_lt_of_le (by norm_num) hρ.1
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    by_contra! h
    have hz : k.val = 0 := by omega
    simp [hz] at hρ0
  have ht0 : 0 ≤ a / ((k.val : ℝ) / q.val) := div_nonneg (by linarith [ha.1]) hρ0.le
  have ht4 : a / ((k.val : ℝ) / q.val) ≤ 1 / 4 :=
    (div_le_iff₀ hρ0).2 (by linarith [ha.2, hρ.1])
  have ht : (a / ((k.val : ℝ) / q.val)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hd := logDeterminantCorrection_profile hne (two_peaks_distinct q hq3)
    (by simpa only [hc] using ht) hs
  rw [hc] at hd
  refine ⟨S, hc, (abs_sub_le _ (logDeterminantCorrection S) _).trans ?_⟩
  rw [add_div]
  linarith [hd.trans he]

/-- The quadratic bound follows from the quantitative Fourier construction and
the rate of the permanent approximation. -/
theorem quadratic_lower_bound_of_fourier_and_permanentDeterminant
    (hF : QuantitativeFourierProfiles) (hP : QuantitativeLogPermanentDeterminant) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) :=
  quadratic_lower_bound_of_quantitative_log_profile
    (quantitativeLogProfile_of_fourier_and_permanentDeterminant hF hP)

end NemethSeberryShu
