import Conjectures.ErdosTuranConjugacyClassOrders.Bands
import Conjectures.ErdosTuranConjugacyClassOrders.PrimeRemainder

/-!
# Theorem B

Joint Poisson limits, with rates, for the prime powers missing from the order below the lower
threshold and the prime powers dividing the order above the upper threshold.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ErdosTuranConjugacyClassOrders

/-- All band counts of an integer `m`: the missing prime powers in the lower bands and the dividing
prime powers in the upper bands. -/
noncomputable def bandCounts (Q₁ Q₂ : ℕ → Prop) (n : ℕ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ)
    (m : ℕ) : Fin I ⊕ Fin J → ℕ :=
  Sum.elim (fun i => missingCount Q₁ (lowBand n x i) m)
    (fun j => dividingCount Q₂ (highBand n y j) m)

/-- The limiting means of the band counts. -/
noncomputable def bandMeans {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) : Fin I ⊕ Fin J → ℝ≥0 :=
  Sum.elim (fun i => (bandDiff lowMean x i).toNNReal) (fun j => (bandDiff highMean y j).toNNReal)

/-- A bound for large `n` on quantities at most one gives a bound from `3` on. -/
lemma uniform_rate {ι : Type*} {F : ℕ → ι → ℝ} {g : ℕ → ℝ} (hg : ∀ n, 3 ≤ n → 0 < g n) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ᶠ n in atTop, ∀ i, F n i ≤ K * g n) (h1 : ∀ n i, F n i ≤ 1) :
    ∃ C, 0 < C ∧ ∀ n, 3 ≤ n → ∀ i, F n i ≤ C * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC, h2⟩ := rate_all (F := fun n => if N ≤ n then 0 else 1) hg (K := 0)
    (eventually_atTop.2 ⟨N, fun n hn => by simp [hn]⟩) fun n _ => by split_ifs <;> norm_num
  refine ⟨C + K, by positivity, fun n hn i => ?_⟩
  have h3 := hg n hn
  have h4 := h2 n hn
  rw [add_mul]
  by_cases hNn : N ≤ n
  · have := hN n hNn i
    nlinarith [mul_pos hC h3]
  · simp only [hNn, ite_false] at h4
    have := h1 n i
    have : 0 ≤ K * g n := by positivity
    linarith

lemma rateB_pos {n : ℕ} (hn : 3 ≤ n) : 0 < rateB n := by
  have h1 := one_lt_log hn
  have h2 := log_pos h1
  unfold rateB; positivity

lemma prob_diff_le_one {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith

/-- **Theorem B, all bands.** Let `x_1 ≤ ... ≤ x_I` and `y_1 ≤ ... ≤ y_J`. The numbers of missing
prime powers (or primes) in the lower bands and of dividing prime powers (or primes) in the upper
bands are, uniformly over all events, within `C (log log n)^2 / log n` of independent Poisson
variables whose means are the successive differences of `λ` and `ν`. -/
theorem bands_poisson {Q₁ Q₂ : ℕ → Prop}
    (hQ₁ : Q₁ = IsPrimePow ∨ Q₁ = Nat.Prime) (hQ₂ : Q₂ = IsPrimePow ∨ Q₂ = Nat.Prime)
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : Monotone x) (hy : Monotone y) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ E : Set (Fin I ⊕ Fin J → ℕ),
      |orderProb n {m | bandCounts Q₁ Q₂ n x y m ∈ E} -
        (Measure.pi fun c => poissonMeasure (bandMeans x y c)).real E| ≤ C * rateB n := by
  choose C1 hC1 h1 using low_band_sum primeCountingRemainder hx
  choose C2 hC2 h2 using high_band_sum primeCountingRemainder hy
  have hc : (0 : ℝ) < condC := by unfold condC; norm_num
  have hK : 0 ≤ (3 + 12240 * condC) + (∑ i, (C1 i + 1) + ∑ j, (C2 j + 4)) := by
    have a1 : 0 ≤ ∑ i, (C1 i + 1) := Finset.sum_nonneg fun i _ => by linarith [hC1 i]
    have a2 : 0 ≤ ∑ j, (C2 j + 4) := Finset.sum_nonneg fun j _ => by linarith [hC2 j]
    positivity
  refine uniform_rate (fun n => rateB_pos) hK ?_ fun n E => prob_diff_le_one
    (orderProb_nonneg _ _) (orderProb_le_one _ _) measureReal_nonneg measureReal_le_one
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2, rateB_facts, order_pi_eventually,
    cut_eventually] with n h1 h2 hr hpi hcut E
  obtain ⟨hn, hL, hr1, hr2, hr3, hr4⟩ := hr
  obtain ⟨-, hL1, -, hA1, -, -, -, hex, -⟩ := hcut
  have ht := scale_pos hn
  have hprob := isProb_fullLaw ht
  have hR0 : 0 ≤ cutR n := by unfold cutR; positivity
  have h3 := hpi {m | bandCounts Q₁ Q₂ n x y m ∈ E}
  rw [pi_eq_full ht] at h3
  generalize hRdef : cutR n = R at *
  set t := scale n with htdef
  set P := Measure.infinitePi (fullLaw t) with hPdef
  -- the cells
  let S : Fin I ⊕ Fin J → Set ℕ := Sum.elim (lowBand n x) (highBand n y)
  let s : Fin I ⊕ Fin J → Set ℕ := Sum.elim (fun _ => {j | j < 1}) (fun _ => {j | 1 ≤ j})
  have hanti := lowerThreshold_antitone hL
  have hmono := upperThreshold_mono hn
  have hlowhigh : ∀ i j, lowerThreshold n (x i) < upperThreshold n (y j) := fun i j => by
    refine lt_of_mul_lt_mul_left ?_ ht.le
    linarith [(h1 i).2.2.2.1, (h2 j).2.2.2.1]
  have hSdisj : ∀ c d, c ≠ d → Disjoint (cellPrimes R (S c)) (cellPrimes R (S d)) := by
    intro c d hcd
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h4 := (mem_cellPrimes.1 hp).2
    have h5 := (mem_cellPrimes.1 hp').2
    rcases c with i | j <;> rcases d with i' | j'
    · have hne : i ≠ i' := fun h => hcd (by rw [h])
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd h5.1 (not_le.2 (h4.2 _ h))
      · exact absurd h4.1 (not_le.2 (h5.2 _ h))
    · exact absurd (h5.1.trans h4.1) (not_le.2 (hlowhigh i j'))
    · exact absurd (h4.1.trans h5.1) (not_le.2 (hlowhigh i' j))
    · have hne : j ≠ j' := fun h => hcd (by rw [h])
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd h5.1 (not_le.2 (h4.2 _ h))
      · exact absurd h4.1 (not_le.2 (h5.2 _ h))
  -- Poisson approximation
  have h4 := cells_poisson (fullLaw t) (fun c => cellPrimes R (S c)) hSdisj s (bandMeans x y) E
  have h5 : ∑ c, (∑ p ∈ cellPrimes R (S c), (fullLaw t p).real (s c) ^ 2 +
      |∑ p ∈ cellPrimes R (S c), (fullLaw t p).real (s c) - bandMeans x y c|) ≤
      (∑ i, C1 i + ∑ j, C2 j) * rateB n := by
    rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
    · have e : ∀ p ∈ cellPrimes R (S (Sum.inl i)), (fullLaw t p).real (s (Sum.inl i)) =
          eulerD (t * p) := fun p hp => by
        have := fullLaw_lt ht (mem_cellPrimes.1 hp).1.2 le_rfl
        rwa [pow_one] at this
      rw [Finset.sum_congr rfl e, Finset.sum_congr rfl fun p hp => by rw [e p hp]]
      have hm : ((bandMeans x y (Sum.inl i) : ℝ≥0) : ℝ) = bandDiff lowMean x i :=
        Real.coe_toNNReal _ (bandDiff_nonneg lowMean_antitone (fun x => (lowMean_pos x).le) hx i)
      rw [hm]
      exact (h1 i).1
    · have e : ∀ p ∈ cellPrimes R (S (Sum.inr j)), (fullLaw t p).real (s (Sum.inr j)) =
          1 - eulerD (t * p) := fun p hp => by
        have := fullLaw_ge ht (mem_cellPrimes.1 hp).1.2 le_rfl
        rwa [pow_one] at this
      rw [Finset.sum_congr rfl e, Finset.sum_congr rfl fun p hp => by rw [e p hp]]
      have hm : ((bandMeans x y (Sum.inr j) : ℝ≥0) : ℝ) = bandDiff highMean y j :=
        Real.coe_toNNReal _ (bandDiff_nonneg highMean_antitone (fun x => (highMean_pos x).le) hy j)
      rw [hm]
      exact (h2 j).1
  -- higher prime powers
  let Bad : Set (ℕ → ℕ) := (⋃ i, badLow R (lowerThreshold n (x i))) ∪
    ⋃ j, badHigh R (upperThreshold n (y j))
  have hBad : P.real Bad ≤ (∑ _i : Fin I, (1 : ℝ) + ∑ _j : Fin J, (4 : ℝ)) * rateB n := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [one_mul]
      exact (badLow_le ht (by linarith [(h1 i).2.1])).trans ((h1 i).2.2.2.2.trans hr1)
    · refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h6 := badHigh_le ht (R := R) (A := upperThreshold n (y j)) (by linarith [(h2 j).2.2.2.1])
      have h7 := (h2 j).2.2.2.2
      have h8 : ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)}
          (fun k => exp (-(t * k))) k ≤ 1 / log n := by
        refine (big_tail_le ht hR0).trans (le_trans ?_ hex)
        unfold excep
        have : 0 ≤ cutA n * eulerD (t * cutA n) :=
          mul_nonneg (by linarith) (eulerD_nonneg (mul_pos ht (by linarith)))
        linarith
      linarith
  have hcount : ∀ ω, ω ∉ Bad → bandCounts Q₁ Q₂ n x y (ordW R ω) =
      fun c => cellCount (cellPrimes R (S c)) (s c) ω := by
    intro ω hω
    simp only [Bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    funext c
    rcases c with i | j
    · exact missing_eq hQ₁ (fun q hq => hq.1) (h1 i).2.2.1 (hω.1 i)
    · exact dividing_eq hQ₂ (fun q hq => hq.1) (hω.2 j)
  have h9 : |P.real {ω | ordW R ω ∈ {m | bandCounts Q₁ Q₂ n x y m ∈ E}} -
      P.real {ω | (fun c => cellCount (cellPrimes R (S c)) (s c) ω) ∈ E}| ≤ P.real Bad := by
    have s1 : {ω | ordW R ω ∈ {m | bandCounts Q₁ Q₂ n x y m ∈ E}} ⊆
        {ω | (fun c => cellCount (cellPrimes R (S c)) (s c) ω) ∈ E} ∪ Bad := fun ω h => by
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · left; rw [Set.mem_ofPred_eq, ← hcount ω hb]; exact h
    have s2 : {ω | (fun c => cellCount (cellPrimes R (S c)) (s c) ω) ∈ E} ⊆
        {ω | ordW R ω ∈ {m | bandCounts Q₁ Q₂ n x y m ∈ E}} ∪ Bad := fun ω h => by
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · left; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcount ω hb]; exact h
    have h5 := (measureReal_mono (μ := P) s1).trans (measureReal_union_le _ _)
    have h6 := (measureReal_mono (μ := P) s2).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  have h10 := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 3 + 12240 * condC by positivity)
  have h11 := h4.trans h5
  have h12 := h9.trans hBad
  have h13 := h3.trans h10
  have e : ((3 + 12240 * condC) + (∑ i, (C1 i + 1) + ∑ j, (C2 j + 4))) * rateB n =
      (3 + 12240 * condC) * rateB n + (∑ _i : Fin I, (1 : ℝ) + ∑ _j : Fin J, (4 : ℝ)) * rateB n +
        (∑ i, C1 i + ∑ j, C2 j) * rateB n := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [e]
  rw [abs_le] at h11 h12 h13 ⊢
  constructor <;> linarith [h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]

end ErdosTuranConjugacyClassOrders
