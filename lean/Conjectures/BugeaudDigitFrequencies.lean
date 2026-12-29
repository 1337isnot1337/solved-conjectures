import Conjectures.BugeaudDigitFrequencies.Lower
import Conjectures.BugeaudDigitFrequencies.Upper
import Conjectures.BugeaudDigitFrequencies.OneDigit

/-!
# Bugeaud, Problem 10.41: badly approximable numbers with prescribed digit frequencies

For every base `b ≥ 2` and every probability vector `p` on the digits, the badly approximable
numbers in `[0,1)` with digit frequencies `p` have Hausdorff dimension `H(p) / log b`. This module
collects all the assertions of Theorem 1 of the written proof
(`results/bugeaud-digit-frequencies/PROOF.md`), without external hypotheses.

* `dimH_bad_freq`: the dimension formula, and `dimH_bad_freq_real` for arbitrary integer parts;
* `dimH_constrained`: the same dimension with bounded count errors and no digit of weight zero;
* `compact_subset_of_two_digits`: the compact sets with explicit constants;
* `dimH_point_mass`, `exceptions_lower`, `point_mass_examples`: a distribution on one digit.

Theorems 2 to 4 and Corollary 5 of the same result folder, which concern a fixed constant of bad
approximation, are not formalized here.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset

variable {b : ℕ} [NeZero b]

theorem Bad.pos_mem {c x : ℝ} (hc : 0 < c) (h : Bad c x) : x ∈ badSet := ⟨c, hc, h⟩

/-- Bounded count errors give the prescribed frequencies. -/
theorem mem_freqSet_of_bounded {p : Fin b → ℝ} {x C : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ i n, |(digitCount b x i n : ℝ) - n * p i| ≤ C) : x ∈ freqSet b p := by
  refine ⟨hx, fun i => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (digitCount b x i n : ℝ) / n - p i = (digitCount b x i n - n * p i) / n := by
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h i n) hn'.le

omit [NeZero b] in
theorem entropy_pos {p : Fin b → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {i j : Fin b}
    (hij : i ≠ j) (hi : 0 < p i) (hj : 0 < p j) : 0 < entropy p := by
  have h1 : p i + p j ≤ 1 := by
    rw [← hs, ← sum_pair hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hp l
  refine sum_pos' (fun l _ => Real.negMulLog_nonneg (hp l)
    (hs ▸ single_le_sum (fun j _ => hp j) (mem_univ l))) ⟨i, mem_univ i, ?_⟩
  rw [Real.negMulLog, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg hi (Real.log_neg hi (by linarith))

/-- The points of `[0,1)` that are badly approximable, have a common bound for all errors of digit
counts in prefixes, and contain no digit of weight zero. -/
def constrainedSet (b : ℕ) [NeZero b] (p : Fin b → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ x ∈ badSet ∧
    (∃ C : ℝ, ∀ i n, |(digitCount b x i n : ℝ) - n * p i| ≤ C) ∧
    ∀ i, p i = 0 → ∀ n, Real.digits x b n ≠ i}

theorem constrainedSet_subset (p : Fin b → ℝ) : constrainedSet b p ⊆ badSet ∩ freqSet b p :=
  fun _ ⟨hx, hbad, ⟨_, hC⟩, _⟩ => ⟨hbad, mem_freqSet_of_bounded hx hC⟩

/-- **Theorem 1, quantitative form.** If at least two digits have positive weight, then for every
sufficiently large `k` there is a compact set of numbers in `[0,1)` that are badly approximable with
constant `b^(-2k)/4`, with all count errors at most `k + b`, without digits of weight zero, and with
dimension at least `H(p)/log b - C log k / k`. The numbers `C` and `k₀` depend on `b` and `p` only. -/
theorem compact_subset_of_two_digits (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (h2 : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j) :
    ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ K : Set ℝ, IsCompact K ∧
      (∀ x ∈ K, x ∈ Set.Ico (0 : ℝ) 1 ∧ Bad (((b : ℝ) ^ (2 * k))⁻¹ / 4) x ∧
        (∀ i n, |(digitCount b x i n : ℝ) - n * p i| ≤ k + b) ∧
        (∀ i, p i = 0 → ∀ n, Real.digits x b n ≠ i)) ∧
      ENNReal.ofReal (entropy p / Real.log b - C * (Real.log k / k)) ≤ dimH K := by
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  exact compact_subset hb p hp hs (entropy_pos hp hs hij hi hj)

theorem le_dimH_constrained (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hH : 0 < entropy p) :
    ENNReal.ofReal (entropy p / Real.log b) ≤ dimH (constrainedSet b p) := by
  obtain ⟨C, k₀, h⟩ := compact_subset hb p hp hs hH
  have h1 : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => entropy p / Real.log b - C * (Real.log k / k)) atTop
      (𝓝 (entropy p / Real.log b)) := by
    simpa using tendsto_const_nhds.sub (h1.const_mul C)
  refine le_of_tendsto (ENNReal.tendsto_ofReal h2) ?_
  filter_upwards [eventually_ge_atTop k₀] with k hk
  obtain ⟨K, -, hK, hdim⟩ := h k hk
  have hb0 : 0 < b := by omega
  exact hdim.trans (dimH_mono fun x hx =>
    ⟨(hK x hx).1, (hK x hx).2.1.pos_mem (by positivity), ⟨_, (hK x hx).2.2.1⟩, (hK x hx).2.2.2⟩)

theorem dimH_bad_freq_le (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    dimH (badSet ∩ freqSet b p) ≤ ENNReal.ofReal (entropy p / Real.log b) :=
  (dimH_mono (Set.inter_subset_right.trans (freqSet_subset_clusterSet b p))).trans
    (dim_clusterSet_le hb p hp hs)

/-- **Theorem 1, the answer to Bugeaud's Problem 10.41.** For every probability vector `p` on the
digits in base `b ≥ 2`, the badly approximable numbers in `[0,1)` with digit frequencies `p` have
Hausdorff dimension `H(p) / log b`. -/
theorem dimH_bad_freq (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    dimH (badSet ∩ freqSet b p) = ENNReal.ofReal (entropy p / Real.log b) := by
  refine le_antisymm (dimH_bad_freq_le hb p hp hs) ?_
  rcases (entropy_nonneg hp hs).eq_or_lt with h | h
  · rw [← h, zero_div, ENNReal.ofReal_zero]; exact zero_le
  · exact (le_dimH_constrained hb p hp hs h).trans (dimH_mono (constrainedSet_subset p))

/-- **Theorem 1, with both extra restrictions.** If at least two digits have positive weight, the
dimension is unchanged when digits of weight zero are forbidden and the count errors must stay
bounded. -/
theorem dimH_constrained (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h2 : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j) :
    dimH (constrainedSet b p) = ENNReal.ofReal (entropy p / Real.log b) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  exact le_antisymm ((dimH_mono (constrainedSet_subset p)).trans (dimH_bad_freq_le hb p hp hs))
    (le_dimH_constrained hb p hp hs (entropy_pos hp hs hij hi hj))

theorem Bad.add_int {c x : ℝ} (h : Bad c x) (n : ℤ) : Bad c (x + n) := by
  simpa using h.add_rat n 1 le_rfl

/-- The formula with arbitrary integer parts: the frequencies are those of the fractional part. -/
theorem dimH_bad_freq_real (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    dimH {x : ℝ | x ∈ badSet ∧ Int.fract x ∈ freqSet b p} =
      ENNReal.ofReal (entropy p / Real.log b) := by
  rw [← dimH_bad_freq hb p hp hs]
  refine le_antisymm ?_ (dimH_mono fun x hx => ⟨hx.1, (Int.fract_eq_self.2 hx.2.1).symm ▸ hx.2⟩)
  have hsub : {x : ℝ | x ∈ badSet ∧ Int.fract x ∈ freqSet b p} ⊆
      ⋃ n : ℤ, (fun y : ℝ => y + n) '' (badSet ∩ freqSet b p) := by
    rintro x ⟨⟨c, hc, h⟩, hf⟩
    refine Set.mem_iUnion.2 ⟨⌊x⌋, Int.fract x, ⟨⟨c, hc, ?_⟩, hf⟩, Int.fract_add_floor x⟩
    have := h.add_int (-⌊x⌋)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun n => ((isometry_add_right (n : ℝ)).dimH_image _).le

/-- **A distribution on one digit.** The dimension is zero. -/
theorem dimH_point_mass (hb : 2 ≤ b) (d : Fin b) :
    dimH (badSet ∩ freqSet b (Pi.single d 1)) = 0 := by
  rw [dimH_bad_freq hb _ (fun i => by by_cases h : i = d <;> simp [h]) (by simp)]
  have : entropy (Pi.single d 1 : Fin b → ℝ) = 0 :=
    sum_eq_zero fun i _ => by by_cases h : i = d <;> simp [h]
  simp [this]

/-- Logarithmically many exceptions to `d` give the frequencies of the point mass at `d`. -/
theorem mem_freqSet_single {d : Fin b} {x C : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - digitCount b x d n ≤ Real.logb 2 n + C) :
    x ∈ freqSet b (Pi.single d 1) := by
  refine ⟨hx, fun i => ?_⟩
  have h0 : Tendsto (fun n : ℕ => Real.log n / n * (Real.log 2)⁻¹ + C / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.mul_const (Real.log 2)⁻¹).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hexc := exceptions_eq b x d n
  have hE : (0 : ℝ) ≤ exceptions b x d n := by positivity
  have hbd : |(digitCount b x i n : ℝ) - n * (Pi.single d 1 : Fin b → ℝ) i| ≤
      exceptions b x d n := by
    by_cases hi : i = d
    · subst hi
      rw [Pi.single_eq_same, mul_one, abs_sub_comm, ← hexc, abs_of_nonneg hE]
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero, Nat.abs_cast]
      have : digitCount b x i n ≤ exceptions b x d n :=
        card_le_card fun j hj => by
          simp only [mem_filter] at hj ⊢
          exact ⟨hj.1, by rw [hj.2]; exact hi⟩
      exact_mod_cast this
  have e : (digitCount b x i n : ℝ) / n - (Pi.single d 1 : Fin b → ℝ) i =
      (digitCount b x i n - n * (Pi.single d 1 : Fin b → ℝ) i) / n := by field_simp
  have e2 : Real.log n / n * (Real.log 2)⁻¹ + C / n = (Real.logb 2 n + C) / n := by
    rw [Real.logb]; field_simp
  rw [e, e2, Real.norm_eq_abs, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (hbd.trans (by rw [hexc]; exact h n hn)) hn'.le

/-- **A distribution on one digit, the examples.** Uncountably many badly approximable numbers with
frequency one for the digit `d` have `log₂ n` exceptions among their first `n` digits, up to an
error of at most `2`. By `exceptions_lower` this order is optimal up to an additive constant. -/
theorem point_mass_examples (hb : 2 ≤ b) (d : Fin b) :
    ¬ {x : ℝ | x ∈ badSet ∩ freqSet b (Pi.single d 1) ∧
      ∀ n : ℕ, 1 ≤ n → |((n : ℝ) - digitCount b x d n) - Real.logb 2 n| ≤ 2}.Countable := by
  intro hc
  refine uncountable_examples hb d (hc.mono ?_)
  rintro x ⟨hx, hbad, h⟩
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  exact ⟨⟨hbad.pos_mem (by positivity), mem_freqSet_single (C := 2) hx fun n hn => by
    have := (abs_le.1 (h n hn)).2; linarith⟩, h⟩

/-! ## Corollaries -/

open Filter Topology Finset

variable {b : ℕ} [NeZero b]

/-- Bad approximation costs no dimension: the digit frequency set itself has the same dimension.
This is the theorem of Besicovitch and Eggleston. -/
theorem dimH_freqSet (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    dimH (freqSet b p) = ENNReal.ofReal (entropy p / Real.log b) :=
  le_antisymm ((dimH_mono (freqSet_subset_clusterSet b p)).trans (dim_clusterSet_le hb p hp hs))
    ((dimH_bad_freq hb p hp hs).ge.trans (dimH_mono Set.inter_subset_right))

/-- The same dimension when `p` is only an accumulation point of the frequencies. -/
theorem dimH_bad_clusterSet (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    dimH (badSet ∩ clusterSet b p) = ENNReal.ofReal (entropy p / Real.log b) :=
  le_antisymm ((dimH_mono Set.inter_subset_right).trans (dim_clusterSet_le hb p hp hs))
    ((dimH_bad_freq hb p hp hs).ge.trans
      (dimH_mono (Set.inter_subset_inter_right _ (freqSet_subset_clusterSet b p))))

/-- The badly approximable numbers that are simply normal in base `b` have dimension one. -/
theorem dimH_bad_simply_normal (hb : 2 ≤ b) :
    dimH (badSet ∩ freqSet b fun _ => 1 / (b : ℝ)) = 1 := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hl : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
  rw [dimH_bad_freq hb _ (fun _ => by positivity) (by simp [hb0])]
  have : entropy (fun _ : Fin b => 1 / (b : ℝ)) = Real.log b := by
    simp [entropy, Real.negMulLog, hb0]
  rw [this, div_self hl, ENNReal.ofReal_one]

theorem Bad.mono {c c' x : ℝ} (hc : c' ≤ c) (h : Bad c x) : Bad c' x :=
  fun q hq a => hc.trans (h q hq a)

/-- With a specified constant of bad approximation `1 / (n + 1)` the dimension tends to
`H(p) / log b` as `n` tends to infinity. -/
theorem tendsto_dimH_bad_const (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    Tendsto (fun n : ℕ => dimH ({x | Bad (1 / ((n : ℝ) + 1)) x} ∩ freqSet b p)) atTop
      (𝓝 (ENNReal.ofReal (entropy p / Real.log b))) := by
  have e : badSet ∩ freqSet b p =
      ⋃ n : ℕ, {x | Bad (1 / ((n : ℝ) + 1)) x} ∩ freqSet b p := by
    rw [← Set.iUnion_inter]
    congr 1
    ext x
    refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
      exact Set.mem_iUnion.2 ⟨n, h.mono hn.le⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      exact ⟨_, by positivity, hn⟩
  rw [← dimH_bad_freq hb p hp hs, e, dimH_iUnion]
  refine tendsto_atTop_iSup fun m n hmn => dimH_mono (Set.inter_subset_inter_left _ fun x hx => ?_)
  exact Bad.mono (Nat.one_div_le_one_div hmn) hx

end BugeaudDigitFrequencies
