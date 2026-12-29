import Conjectures.ErdosTuranConjugacyClassOrders.Events
import Conjectures.ErdosTuranConjugacyClassOrders.ThresholdSums
import Conjectures.ErdosTuranConjugacyClassOrders.PoissonCells

/-!
# Counts of missing and dividing prime powers in bands
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ErdosTuranConjugacyClassOrders

/-- The number of `q ∈ S` satisfying `Q` that do not divide `m`. -/
noncomputable def missingCount (Q : ℕ → Prop) (S : Set ℕ) (m : ℕ) : ℕ :=
  {q | q ∈ S ∧ Q q ∧ ¬ q ∣ m}.ncard

/-- The number of `q ∈ S` satisfying `Q` that divide `m`. -/
noncomputable def dividingCount (Q : ℕ → Prop) (S : Set ℕ) (m : ℕ) : ℕ :=
  {q | q ∈ S ∧ Q q ∧ q ∣ m}.ncard

/-- The band `(B_n(x_{i+1}), B_n(x_i)]`; for the last index it is `[0, B_n(x_i)]`. -/
def lowBand (n : ℕ) {I : ℕ} (x : Fin I → ℝ) (i : Fin I) : Set ℕ :=
  {q | (q : ℝ) ≤ lowerThreshold n (x i) ∧ ∀ j, i < j → lowerThreshold n (x j) < q}

/-- The band `[C_n(y_j), C_n(y_{j+1}))`; for the last index it is `[C_n(y_j), ∞)`. -/
def highBand (n : ℕ) {J : ℕ} (y : Fin J → ℝ) (j : Fin J) : Set ℕ :=
  {q | upperThreshold n (y j) ≤ q ∧ ∀ i, j < i → (q : ℝ) < upperThreshold n (y i)}

/-- The difference `f(x_i) - f(x_{i+1})`, or `f(x_i)` for the last index. -/
noncomputable def bandDiff (f : ℝ → ℝ) {I : ℕ} (x : Fin I → ℝ) (i : Fin I) : ℝ :=
  f (x i) - if h : (i : ℕ) + 1 < I then f (x ⟨i + 1, h⟩) else 0

lemma kind_prime {Q : ℕ → Prop} (hQ : Q = IsPrimePow ∨ Q = Nat.Prime) {q : ℕ} (h : q.Prime) :
    Q q := by
  rcases hQ with rfl | rfl
  · exact h.isPrimePow
  · exact h

lemma kind_pow {Q : ℕ → Prop} (hQ : Q = IsPrimePow ∨ Q = Nat.Prime) {q : ℕ} (h : Q q) :
    ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r = q := by
  have : IsPrimePow q := by
    rcases hQ with rfl | rfl
    · exact h
    · exact h.isPrimePow
  exact (isPrimePow_nat_iff q).1 this

open Classical in
/-- The primes of a set up to `R`. -/
noncomputable def cellPrimes (R : ℝ) (S : Set ℕ) : Finset ℕ := (primesR R).filter (· ∈ S)

lemma mem_cellPrimes {R : ℝ} {S : Set ℕ} {p : ℕ} :
    p ∈ cellPrimes R S ↔ ((p : ℝ) ≤ R ∧ p.Prime) ∧ p ∈ S := by
  classical
  rw [cellPrimes, Finset.mem_filter, mem_primesR]

lemma cellCount_eq (A : Finset ℕ) (s : Set ℕ) (ω : ℕ → ℕ) :
    cellCount A s ω = {p | p ∈ A ∧ ω p ∈ s}.ncard := by
  classical
  have e : {p | p ∈ A ∧ ω p ∈ s} = ((A.filter fun p => ω p ∈ s : Finset ℕ) : Set ℕ) := by
    ext p; simp
  rw [e, Set.ncard_coe_finset, cellCount, Finset.card_filter]
  rfl

lemma missing_eq {Q : ℕ → Prop} (hQ : Q = IsPrimePow ∨ Q = Nat.Prime) {S : Set ℕ} {R B : ℝ}
    {ω : ℕ → ℕ} (hS : ∀ q ∈ S, (q : ℝ) ≤ B) (hBR : B ≤ R) (hb : ω ∉ badLow R B) :
    missingCount Q S (ordW R ω) = cellCount (cellPrimes R S) {j | j < 1} ω := by
  rw [missingCount, cellCount_eq]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, mem_cellPrimes]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := kind_pow hQ h2
    have hB := hS _ h1
    have hpR : p ∈ primesR R := by
      refine mem_primesR.2 ⟨le_trans ?_ (hB.trans hBR), hp⟩
      exact_mod_cast Nat.le_self_pow (by omega) p
    rcases hr.eq_or_lt with rfl | hr2
    · rw [pow_one] at *
      refine ⟨⟨mem_primesR.1 hpR, h1⟩, ?_⟩
      by_contra h
      push Not at h
      exact h3 (by simpa using (dvd_ordW hp le_rfl).2 ⟨hpR, h⟩)
    · exfalso
      refine hb ⟨p, hpR, r, hr2, by exact_mod_cast hB, ?_⟩
      by_contra h
      push Not at h
      exact h3 ((dvd_ordW hp hr).2 ⟨hpR, h⟩)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, kind_prime hQ h1.2, fun h => ?_⟩
    have := ((dvd_ordW (R := R) (ω := ω) h1.2 le_rfl).1 (by simpa using h)).2
    omega

lemma dividing_eq {Q : ℕ → Prop} (hQ : Q = IsPrimePow ∨ Q = Nat.Prime) {S : Set ℕ} {R A : ℝ}
    {ω : ℕ → ℕ} (hS : ∀ q ∈ S, A ≤ (q : ℝ)) (hb : ω ∉ badHigh R A) :
    dividingCount Q S (ordW R ω) = cellCount (cellPrimes R S) {j | 1 ≤ j} ω := by
  rw [dividingCount, cellCount_eq]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, mem_cellPrimes]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := kind_pow hQ h2
    obtain ⟨hpR, h4⟩ := (dvd_ordW hp hr).1 h3
    rcases hr.eq_or_lt with rfl | hr2
    · rw [pow_one] at *
      exact ⟨⟨mem_primesR.1 hpR, h1⟩, h4⟩
    · exact absurd ⟨p, hpR, r, hr2, by exact_mod_cast hS _ h1, h4⟩ hb
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, kind_prime hQ h1.2, ?_⟩
    simpa using (dvd_ordW (R := R) (ω := ω) h1.2 le_rfl).2 ⟨mem_primesR.2 h1, h3⟩

lemma lowerThreshold_antitone {n : ℕ} (hL : 0 < log (n : ℝ)) : Antitone (lowerThreshold n) := by
  intro x x' h
  have := bc_pos
  unfold lowerThreshold
  gcongr

lemma upperThreshold_mono {n : ℕ} (hn : 0 < n) : Monotone (upperThreshold n) := by
  intro x x' h
  have := scale_pos hn
  unfold upperThreshold
  gcongr

lemma lowMean_antitone : Antitone lowMean := fun x x' h => by unfold lowMean; gcongr

lemma highMean_antitone : Antitone highMean := fun x x' h => by
  have := bc_pos
  unfold highMean; gcongr

lemma bandDiff_nonneg {f : ℝ → ℝ} (hf : Antitone f) (h0 : ∀ x, 0 ≤ f x) {I : ℕ} {x : Fin I → ℝ}
    (hx : Monotone x) (i : Fin I) : 0 ≤ bandDiff f x i := by
  unfold bandDiff
  split_ifs with h
  · exact sub_nonneg.2 (hf (hx (by rw [Fin.le_def]; simp)))
  · rw [sub_zero]; exact h0 _

lemma rateB_facts : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < log (n : ℝ) ∧ 1 / log n ≤ rateB n ∧
    log (log n) / log n ≤ rateB n ∧ rateB n ≤ 1 ∧ 0 < rateB n := by
  filter_upwards [eventually_gt_atTop 0, log_eventually 1, loglog_eventually 1,
    loglog_sq_small one_pos] with n hn hL hl hs
  have hL0 : 0 < log (n : ℝ) := by linarith
  have h2 : log (log (n : ℝ)) ≤ log (log n) ^ 2 := le_self_pow₀ hl (by norm_num)
  unfold rateB
  refine ⟨hn, hL0, by gcongr; linarith, by gcongr, ?_, by positivity⟩
  rw [div_le_one hL0]; linarith

lemma sq_and_diff {A : Finset ℕ} {f : ℕ → ℝ} {m C w e : ℝ} (h0 : ∀ p ∈ A, 0 ≤ f p)
    (he : ∀ p ∈ A, f p ≤ e) (hew : e ≤ w) (hw1 : w ≤ 1) (hw0 : 0 < w) (hC : 0 ≤ C)
    (h : |∑ p ∈ A, f p - m| ≤ C * w) :
    ∑ p ∈ A, f p ^ 2 + |∑ p ∈ A, f p - m| ≤ (|m| + 2 * C) * w := by
  have h1 : ∑ p ∈ A, f p ^ 2 ≤ w * ∑ p ∈ A, f p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right ((he p hp).trans hew) (h0 p hp)
  have h2 : ∑ p ∈ A, f p ≤ |m| + C := by
    have := (abs_le.1 h).2
    have h3 := le_abs_self m
    have : C * w ≤ C := mul_le_of_le_one_right hC hw1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hw0.le]

/-- The cell estimate for a lower band. -/
lemma low_band_sum (hP : PrimeCountingRemainder) {I : ℕ} {x : Fin I → ℝ} (hx : Monotone x)
    (i : Fin I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ p ∈ cellPrimes (cutR n) (lowBand n x i), eulerD (scale n * p) ^ 2 +
      |∑ p ∈ cellPrimes (cutR n) (lowBand n x i), eulerD (scale n * p) - bandDiff lowMean x i|) ≤
      C * rateB n ∧
    2 ≤ lowerThreshold n (x i) ∧ lowerThreshold n (x i) ≤ cutR n ∧
    scale n * lowerThreshold n (x i) ≤ 1 ∧
    √(lowerThreshold n (x i)) * eulerD (scale n * lowerThreshold n (x i)) ≤ 1 / log n := by
  classical
  obtain ⟨C1, hC1, h1⟩ := low_sum hP (x i)
  -- the difference estimate
  have hdiff : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |∑ p ∈ cellPrimes (cutR n) (lowBand n x i), eulerD (scale n * p) - bandDiff lowMean x i| ≤
        C * rateB n := by
    by_cases h : (i : ℕ) + 1 < I
    · obtain ⟨C2, hC2, h2⟩ := low_sum hP (x ⟨i + 1, h⟩)
      refine ⟨C1 + C2, by positivity, ?_⟩
      filter_upwards [h1, h2, rateB_facts] with n h1 h2 hr
      have hanti := lowerThreshold_antitone hr.2.1
      have hle : lowerThreshold n (x ⟨i + 1, h⟩) ≤ lowerThreshold n (x i) :=
        hanti (hx (by rw [Fin.le_def]; simp))
      have e : cellPrimes (cutR n) (lowBand n x i) =
          primesR (lowerThreshold n (x i)) \ primesR (lowerThreshold n (x ⟨i + 1, h⟩)) := by
        ext p
        rw [mem_cellPrimes, Finset.mem_sdiff, mem_primesR, mem_primesR]
        constructor
        · rintro ⟨⟨_, h4⟩, h5, h6⟩
          exact ⟨⟨h5, h4⟩, fun h7 => absurd h7.1 (not_le.2 (h6 _ (by rw [Fin.lt_def]; simp)))⟩
        · rintro ⟨⟨h4, h5⟩, h6⟩
          refine ⟨⟨h4.trans h1.2.2.1, h5⟩, h4, fun j hj => ?_⟩
          have h7 : lowerThreshold n (x ⟨i + 1, h⟩) < p := by
            by_contra h8; exact h6 ⟨not_lt.1 h8, h5⟩
          refine lt_of_le_of_lt (hanti (hx ?_)) h7
          rw [Fin.le_def]; exact Nat.succ_le_of_lt hj
      have hsub : primesR (lowerThreshold n (x ⟨i + 1, h⟩)) ⊆ primesR (lowerThreshold n (x i)) :=
        fun p hp => mem_primesR.2 ⟨(mem_primesR.1 hp).1.trans hle, (mem_primesR.1 hp).2⟩
      rw [e, Finset.sum_sdiff_eq_sub hsub, bandDiff, dite_eq_left h, add_mul]
      have a1 := abs_le.1 h1.1
      have a2 := abs_le.1 h2.1
      rw [abs_le]; constructor <;> linarith
    · refine ⟨C1, hC1, ?_⟩
      filter_upwards [h1] with n h1
      have e : cellPrimes (cutR n) (lowBand n x i) = primesR (lowerThreshold n (x i)) := by
        ext p
        rw [mem_cellPrimes, mem_primesR]
        constructor
        · rintro ⟨⟨_, h4⟩, h5, _⟩; exact ⟨h5, h4⟩
        · rintro ⟨h4, h5⟩
          refine ⟨⟨h4.trans h1.2.2.1, h5⟩, h4, fun j hj => absurd j.2 ?_⟩
          rw [Fin.lt_def] at hj; omega
      rw [e, bandDiff, dite_eq_right h, sub_zero]
      exact h1.1
  obtain ⟨C, hC, h2⟩ := hdiff
  refine ⟨|bandDiff lowMean x i| + 2 * C, by positivity, ?_⟩
  filter_upwards [h1, h2, rateB_facts] with n h1 h2 hr
  obtain ⟨hn, hL, hr1, -, hr3, hr4⟩ := hr
  have ht := scale_pos hn
  refine ⟨sq_and_diff (e := 1 / log n) (fun p hp => ?_) (fun p hp => ?_) hr1 hr3 hr4 hC h2, h1.2⟩
  · have := (mem_cellPrimes.1 hp).1.2.pos
    exact eulerD_nonneg (by positivity)
  · obtain ⟨⟨-, h4⟩, h5, -⟩ := mem_cellPrimes.1 hp
    have h6 := h4.pos
    have h7 : 1 ≤ √(lowerThreshold n (x i)) := by rw [one_le_sqrt]; linarith [h1.2.1]
    have hB0 : 0 < lowerThreshold n (x i) := by linarith [h1.2.1]
    calc _ ≤ eulerD (scale n * lowerThreshold n (x i)) :=
          eulerD_mono (by positivity) (by gcongr)
      _ ≤ _ := le_mul_of_one_le_left (eulerD_nonneg (by positivity)) h7
      _ ≤ _ := h1.2.2.2.2

/-- The cell estimate for an upper band. -/
lemma high_band_sum (hP : PrimeCountingRemainder) {J : ℕ} {y : Fin J → ℝ} (hy : Monotone y)
    (j : Fin J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ p ∈ cellPrimes (cutR n) (highBand n y j), (1 - eulerD (scale n * p)) ^ 2 +
      |∑ p ∈ cellPrimes (cutR n) (highBand n y j), (1 - eulerD (scale n * p)) -
        bandDiff highMean y j|) ≤ C * rateB n ∧
    2 ≤ upperThreshold n (y j) ∧ upperThreshold n (y j) ≤ cutR n ∧
    2 ≤ scale n * upperThreshold n (y j) ∧
    √(cutR n) * (3 * exp (-(scale n * upperThreshold n (y j)))) ≤ 1 / log n := by
  classical
  obtain ⟨C1, hC1, h1⟩ := high_sum hP (y j)
  have hdiff : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |∑ p ∈ cellPrimes (cutR n) (highBand n y j), (1 - eulerD (scale n * p)) -
        bandDiff highMean y j| ≤ C * rateB n := by
    by_cases h : (j : ℕ) + 1 < J
    · obtain ⟨C2, hC2, h2⟩ := high_sum hP (y ⟨j + 1, h⟩)
      refine ⟨C1 + C2, by positivity, ?_⟩
      filter_upwards [h1, h2, rateB_facts] with n h1 h2 hr
      have hmono := upperThreshold_mono hr.1
      have hle : upperThreshold n (y j) ≤ upperThreshold n (y ⟨j + 1, h⟩) :=
        hmono (hy (by rw [Fin.le_def]; simp))
      have e : cellPrimes (cutR n) (highBand n y j) =
          (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n (y j) ≤ p) \
            (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n (y ⟨j + 1, h⟩) ≤ p) := by
        ext p
        rw [mem_cellPrimes, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, mem_primesR]
        constructor
        · rintro ⟨h4, h5, h6⟩
          exact ⟨⟨h4, h5⟩, fun h7 => absurd h7.2 (not_le.2 (h6 _ (by rw [Fin.lt_def]; simp)))⟩
        · rintro ⟨⟨h4, h5⟩, h6⟩
          refine ⟨h4, h5, fun i hi => ?_⟩
          have h7 : (p : ℝ) < upperThreshold n (y ⟨j + 1, h⟩) := by
            by_contra h8; exact h6 ⟨h4, not_lt.1 h8⟩
          refine lt_of_lt_of_le h7 (hmono (hy ?_))
          rw [Fin.le_def]; exact Nat.succ_le_of_lt hi
      have hsub : (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n (y ⟨j + 1, h⟩) ≤ p) ⊆
          (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n (y j) ≤ p) := fun p hp => by
        rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hle.trans hp.2⟩
      rw [e, Finset.sum_sdiff_eq_sub hsub, bandDiff, dite_eq_left h, add_mul]
      have a1 := abs_le.1 h1.1
      have a2 := abs_le.1 h2.1
      rw [abs_le]; constructor <;> linarith
    · refine ⟨C1, hC1, ?_⟩
      filter_upwards [h1] with n h1
      have e : cellPrimes (cutR n) (highBand n y j) =
          (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n (y j) ≤ p) := by
        ext p
        rw [mem_cellPrimes, Finset.mem_filter, mem_primesR]
        refine and_congr_right fun _ => ⟨fun h5 => h5.1, fun h5 => ⟨h5, fun i hi => absurd i.2 ?_⟩⟩
        rw [Fin.lt_def] at hi; omega
      rw [e, bandDiff, dite_eq_right h, sub_zero]
      exact h1.1
  obtain ⟨C, hC, h2⟩ := hdiff
  refine ⟨|bandDiff highMean y j| + 2 * C, by positivity, ?_⟩
  filter_upwards [h1, h2, rateB_facts] with n h1 h2 hr
  obtain ⟨hn, hL, hr1, -, hr3, hr4⟩ := hr
  have ht := scale_pos hn
  refine ⟨sq_and_diff (e := 1 / log n) (fun p hp => ?_) (fun p hp => ?_) hr1 hr3 hr4 hC h2, h1.2⟩
  · have := (mem_cellPrimes.1 hp).1.2.pos
    linarith [eulerD_le_one (z := scale n * p) (by positivity)]
  · obtain ⟨-, h5, -⟩ := mem_cellPrimes.1 hp
    have h6 : scale n * upperThreshold n (y j) ≤ scale n * p := by gcongr
    have h7 : 1 ≤ √(cutR n) := by rw [one_le_sqrt]; linarith [h1.2.1, h1.2.2.1]
    have h8 := (one_sub_eulerD_near (z := scale n * p) (by linarith [h1.2.2.2.1])).2
    have h9 : exp (-(scale n * p)) ≤ 1 := (exp_lt_one' (by linarith [h1.2.2.2.1])).le
    have h10 : exp (-(scale n * p)) ≤ exp (-(scale n * upperThreshold n (y j))) := by gcongr
    have h11 := exp_pos (-(scale n * (p : ℝ)))
    calc _ ≤ 3 * exp (-(scale n * p)) := by nlinarith
      _ ≤ 3 * exp (-(scale n * upperThreshold n (y j))) := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h7
      _ ≤ _ := h1.2.2.2.2

end ErdosTuranConjugacyClassOrders
