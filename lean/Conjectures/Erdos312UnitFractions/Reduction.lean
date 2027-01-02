import Conjectures.Erdos312UnitFractions.Statements

/-!
# The reduction to primes (`frequency-count.md`, "Consequences for the question")

Deductions from the main estimate (1): the bound (2) on the mass, the composite theorem, the
equivalence of the full question with its prime restriction, and the passage between a
linear mass bound and the strict exponential inequality.
-/

namespace Erdos312UnitFractions

open Real Finset

/-! ### Vector subsums -/

/-- The submultiset using `c_p` copies of each `p ∈ P`. -/
def vecMultiset (P : Finset ℕ) (c : ℕ → ℕ) : Multiset ℕ :=
  ∑ p ∈ P, Multiset.replicate (c p) p

lemma mass_vecMultiset (P : Finset ℕ) (c : ℕ → ℕ) : mass (vecMultiset P c) = vecSum P c := by
  unfold vecMultiset vecSum
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mass_add, ih,
      mass_replicate]

lemma count_vecMultiset {P : Finset ℕ} {c : ℕ → ℕ} (q : ℕ) :
    (vecMultiset P c).count q = if q ∈ P then c q else 0 := by
  unfold vecMultiset
  rw [Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp only [Multiset.count_replicate]; simp [hb]
    · intro h'; exact absurd h h'
  · refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Multiset.count_replicate]
    have : b ≠ q := fun e => h (e ▸ hb)
    simp [this]

lemma vecMultiset_le {R : Multiset ℕ} {P : Finset ℕ} {c : ℕ → ℕ}
    (hc : ∀ p ∈ P, c p ≤ R.count p) : vecMultiset P c ≤ R := by
  rw [Multiset.le_iff_count]
  intro q
  rw [count_vecMultiset]
  split_ifs with h
  · exact hc q h
  · exact Nat.zero_le _

lemma mem_vecMultiset {P : Finset ℕ} {c : ℕ → ℕ} {q : ℕ} (h : q ∈ vecMultiset P c) : q ∈ P := by
  have := Multiset.count_pos.2 h
  rw [count_vecMultiset] at this
  split_ifs at this with hq
  · exact hq
  · simp at this

/-- A family inside a multiset with no subsum in `(1 - e^{-x}, 1]` has no close subsum. -/
lemma not_hasCloseSubsum {R : Multiset ℕ} {x : ℝ}
    (hno : ∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1)) {P : Finset ℕ}
    {m : ℕ → ℕ} (hm : ∀ p ∈ P, m p ≤ R.count p) : ¬ HasCloseSubsum x P m := by
  rintro ⟨c, hc, h1, h2⟩
  apply hno (vecMultiset P c) (vecMultiset_le fun p hp => (hc p hp).trans (hm p hp))
  rw [mass_vecMultiset]
  exact ⟨h1, h2.le⟩

/-! ### Splitting the mass -/

lemma mass_eq_parts (R : Multiset ℕ) :
    mass R = compositePart R +
      ∑ p ∈ R.toFinset.filter Nat.Prime, (R.count p : ℝ) * ((p : ℝ))⁻¹ := by
  rw [mass_eq_sum_count, compositePart, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma term_nonneg (R : Multiset ℕ) (p : ℕ) : 0 ≤ (R.count p : ℝ) * ((p : ℝ))⁻¹ := by
  positivity

/-- `M(R) ≤ ∑_{composite} + ∑_p min(m_p/p, (log p)/x) + ∑_{heavy} m_p/p` for `x > 0`. -/
lemma mass_le_parts (R : Multiset ℕ) {x : ℝ} (hx : 0 < x) :
    mass R ≤ compositePart R + primePart x R + heavyPart x R := by
  have hH : heavyPart x R = ∑ p ∈ R.toFinset.filter Nat.Prime,
      if Real.log p / x < (R.count p : ℝ) * ((p : ℝ))⁻¹ then
        (R.count p : ℝ) * ((p : ℝ))⁻¹ else 0 := by
    rw [heavyPart, heavySet, Finset.sum_filter]
  rw [mass_eq_parts, add_assoc, hH, primePart, ← Finset.sum_add_distrib]
  gcongr with p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
  have hlog : 0 ≤ Real.log p / x := div_nonneg (Real.log_nonneg hp1) hx.le
  split_ifs with h
  · have := term_nonneg R p
    have : 0 ≤ min ((R.count p : ℝ) * ((p : ℝ))⁻¹) (Real.log p / x) := le_min this hlog
    linarith
  · rw [not_lt] at h
    rw [min_eq_left h, add_zero]

/-- In a compressed multiset each heavy term `m_p / p` is less than `1`. -/
lemma heavy_term_lt_one {R : Multiset ℕ} (hc : Compressed R) {x : ℝ} {p : ℕ}
    (hp : p ∈ heavySet x R) : (R.count p : ℝ) * ((p : ℝ))⁻¹ < 1 := by
  have hpp : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have hlt : R.count p < p := hc p p hpp dvd_rfl
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  rw [← div_eq_mul_inv, div_lt_one hpR]
  exact_mod_cast hlt

lemma sum_heavy_le_card {R : Multiset ℕ} (hc : Compressed R) {x : ℝ} {Q : Finset ℕ}
    (hQ : Q ⊆ heavySet x R) : ∑ p ∈ Q, (R.count p : ℝ) * ((p : ℝ))⁻¹ ≤ Q.card := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun p hp => by rw [Nat.cast_one]; exact (heavy_term_lt_one hc (hQ hp)).le

lemma mem_heavySet {x : ℝ} {R : Multiset ℕ} {p : ℕ} :
    p ∈ heavySet x R ↔ p ∈ R ∧ p.Prime ∧
      Real.log p / x < (R.count p : ℝ) * ((p : ℝ))⁻¹ := by
  simp [heavySet, and_assoc]

/-- The heavy primes, with all their copies, as a submultiset. -/
lemma heavyPart_eq_mass (x : ℝ) (R : Multiset ℕ) :
    heavyPart x R = mass (vecMultiset (heavySet x R) fun p => R.count p) := by
  rw [mass_vecMultiset]; rfl

/-! ### From a linear mass bound to the strict exponential inequality -/

lemma gap_eq_exp {A : Multiset ℕ} (hg : 0 < gap A) : gap A = Real.exp (-Real.log (gap A)⁻¹) := by
  rw [Real.log_inv, neg_neg, Real.exp_log hg]

/-- If `M(A) ≤ C · max(x₀, log (1/Δ(A)))` on a class of multisets with positive gap, then
`Δ(A) < e^{-K/C}` whenever `M(A) > K ≥ C x₀ + 1`. -/
theorem exp_of_linear {Pr : Multiset ℕ → Prop} {C x₀ : ℝ} (hC : 0 < C)
    (h : ∀ A, Pr A → 0 < gap A → mass A ≤ C * max x₀ (Real.log (gap A)⁻¹)) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A, Pr A → K < mass A → gap A < Real.exp (-c * K) := by
  refine ⟨1 / C, by positivity, C * x₀ + 1, fun K hK A hA hm => ?_⟩
  rcases (gap_nonneg A).eq_or_lt with h0 | h0
  · rw [← h0]; exact Real.exp_pos _
  · have h1 := h A hA h0
    rw [mul_max_of_nonneg _ _ hC.le] at h1
    have h2 : K < C * Real.log (gap A)⁻¹ := by
      rcases le_total (C * x₀) (C * Real.log (gap A)⁻¹) with h3 | h3
      · rw [max_eq_right h3] at h1; linarith
      · rw [max_eq_left h3] at h1; linarith
    rw [gap_eq_exp h0]
    refine Real.exp_lt_exp.2 ?_
    have : K / C < Real.log (gap A)⁻¹ := by rw [div_lt_iff₀ hC]; linarith
    rw [show -(1 / C) * K = -(K / C) by ring]
    linarith

/-- For bounded thresholds the constant can be reduced (`frequency-count.md`: "for bounded
`K > 1` the gap is at most `1/2`"): the note's form and the all-`K > 1` form are equivalent. -/
theorem erdos312_iff_allK : Erdos312 ↔ Erdos312AllK := by
  constructor
  · rintro ⟨c, hc, K₀, h⟩
    set K₁ := max K₀ 1
    refine ⟨min c (Real.log 2 / (2 * K₁)), lt_min hc (by positivity), fun K hK A hA hm => ?_⟩
    have hK1 : (1 : ℝ) ≤ K₁ := le_max_right _ _
    by_cases hKK : K₀ ≤ K
    · refine lt_of_lt_of_le (h K hKK A hA hm) (Real.exp_le_exp.2 ?_)
      have : min c (Real.log 2 / (2 * K₁)) ≤ c := min_le_left _ _
      nlinarith
    · have hg := gap_le_half hA (by linarith)
      have hlt : K < K₁ := lt_of_lt_of_le (not_le.1 hKK) (le_max_left _ _)
      have hcK : min c (Real.log 2 / (2 * K₁)) * K < Real.log 2 := by
        have h1 : min c (Real.log 2 / (2 * K₁)) ≤ Real.log 2 / (2 * K₁) := min_le_right _ _
        have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : min c (Real.log 2 / (2 * K₁)) * K ≤ Real.log 2 / (2 * K₁) * K₁ := by
          apply mul_le_mul h1 hlt.le (by linarith) (by positivity)
        have : Real.log 2 / (2 * K₁) * K₁ = Real.log 2 / 2 := by field_simp
        linarith
      have : (1 : ℝ) / 2 < Real.exp (-(min c (Real.log 2 / (2 * K₁))) * K) := by
        rw [neg_mul, Real.exp_neg, one_div]
        refine (inv_lt_inv₀ two_pos (Real.exp_pos _)).2 ?_
        calc Real.exp (min c (Real.log 2 / (2 * K₁)) * K) < Real.exp (Real.log 2) :=
              Real.exp_lt_exp.2 hcK
          _ = 2 := Real.exp_log (by norm_num)
      linarith
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, 2, fun K hK A hA hm => h K (by linarith) A hA hm⟩

/-! ### Consequences of the main estimate -/

/-- **Display (2) of `frequency-count.md`.** Assuming the main estimate (1): for every
`x ≥ max(x₀, log (1/Δ(A)))` there is a compressed remainder `R` (members in `[2, e^x)`
dividing members of `A`, no subsum in `(1 - e^{-x}, 1]`) with
`M(A) ≤ 1 + C x + ∑_{p : m_p/p > (log p)/x} m_p/p`. -/
theorem mass_le_heavyPart (hF : FrequencyMainEstimate) :
    ∃ C x₀ : ℝ, 1 ≤ x₀ ∧ ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → 0 < gap A →
      ∀ x ≥ x₀, Real.log (gap A)⁻¹ ≤ x →
      ∃ R : Multiset ℕ, Compressed R ∧
        (∀ n ∈ R, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ ∃ m ∈ A, n ∣ m) ∧
        (∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1)) ∧
        mass A ≤ 1 + C * x + heavyPart x R := by
  obtain ⟨C, x₀, hF⟩ := hF
  refine ⟨C, max x₀ 1, le_max_right _ _, fun A hA hg x hx hlx => ?_⟩
  obtain ⟨R, hmR, hc, hmem, hno⟩ := compressed_remainder hA hg hlx
  refine ⟨R, hc, hmem, hno, ?_⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : (0 : ℝ) < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
  have h1 := hF x hx0 R (fun n hn => ⟨(hmem n hn).1, (hmem n hn).2.1,
    (hc.count_lt_minFac (hmem n hn).1).le⟩) hno
  have h2 := mass_le_parts R hx1
  linarith

/-- The full question is equivalent to its restriction to prime denominators, given the main
estimate (1) of `frequency-count.md`. -/
theorem erdos312_iff_primes (hF : FrequencyMainEstimate) : Erdos312 ↔ Erdos312Primes := by
  constructor
  · rintro ⟨c, hc, K₀, h⟩
    exact ⟨c, hc, K₀, fun K hK A hA hm => h K hK A (fun n hn => (hA n hn).pos) hm⟩
  · rintro ⟨c, hc, K₀, hP⟩
    obtain ⟨C, x₀, hx₀, hM⟩ := mass_le_heavyPart hF
    set C' := 1 + |C| + 2 / c + 2 * |K₀|
    have hC' : 0 < C' := by positivity
    refine exp_of_linear (Pr := fun A => ∀ n ∈ A, 0 < n) (x₀ := x₀) hC' fun A hA hg => ?_
    set x := max x₀ (Real.log (gap A)⁻¹)
    have hx1 : 1 ≤ x := hx₀.trans (le_max_left _ _)
    obtain ⟨R, hc', hmem, hno, hmass⟩ := hM A hA hg x (le_max_left _ _) (le_max_right _ _)
    set H := vecMultiset (heavySet x R) fun p => R.count p
    have hHR : H ≤ R := vecMultiset_le fun p _ => le_rfl
    have hHp : ∀ n ∈ H, n.Prime := fun n hn =>
      (mem_heavySet.1 (mem_vecMultiset hn)).2.1
    -- the gap of the heavy part is at least `e^{-x}`
    have hgH : Real.exp (-x) ≤ gap H := by
      obtain ⟨S, hS, hmS, h1⟩ := best_attained H
      have : ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1) := hno S (hS.trans hHR)
      unfold gap
      rw [← hmS] at h1 ⊢
      by_contra h2
      exact this ⟨by linarith, h1⟩
    have hmH : mass H ≤ (2 / c + 2 * |K₀|) * x := by
      by_cases hbig : 2 * K₀ < mass H ∧ 0 < mass H
      · have h3 := hP (mass H / 2) (by linarith) H hHp (by linarith)
        have h4 : Real.exp (-x) < Real.exp (-c * (mass H / 2)) := lt_of_le_of_lt hgH h3
        rw [Real.exp_lt_exp] at h4
        have : mass H < 2 * x / c := by
          rw [lt_div_iff₀ hc]; linarith
        have : 2 * x / c = 2 / c * x := by ring
        nlinarith [abs_nonneg K₀]
      · rw [not_and_or, not_lt, not_lt] at hbig
        rcases hbig with h | h
        · nlinarith [le_abs_self K₀, abs_nonneg K₀, div_pos two_pos hc]
        · nlinarith [abs_nonneg K₀, div_pos two_pos hc]
    rw [heavyPart_eq_mass] at hmass
    have : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    nlinarith

/-- **Composite denominators** (`frequency-count.md`): given the main estimate (1), the full
conjectured rate holds for multisets of composite numbers whose multiplicities are at most
their least prime factor, before any compression. -/
theorem composite_rate (hF : FrequencyMainEstimate) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime ∧ A.count n ≤ n.minFac) →
      K < mass A → gap A < Real.exp (-c * K) := by
  obtain ⟨C, x₀, hF⟩ := hF
  set x₁ := max x₀ 1
  refine exp_of_linear (C := 1 + |C|) (x₀ := x₁) (by positivity) fun A hA hg => ?_
  set x := max x₁ (Real.log (gap A)⁻¹)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hApos : ∀ n ∈ A, 0 < n := fun n hn => by have := (hA n hn).1; omega
  obtain ⟨R, hRA, hm, hlt⟩ := exists_remainder hApos
  have hno := no_subsum_of_le_gap (exp_neg_le_gap hg (le_max_right x₁ _))
  have hnoR : ∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1) :=
    fun S hS => hno S (hS.trans hRA)
  have hmemR : ∀ n ∈ R, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ R.count n ≤ n.minFac := by
    intro n hn
    have hnA := Multiset.mem_of_le hRA hn
    refine ⟨(hA n hnA).1, ?_, (Multiset.le_iff_count.1 hRA n).trans (hA n hnA).2.2⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hApos n hnA
    have h2 : (n : ℝ) < (gap A)⁻¹ := by rw [lt_inv_comm₀ hnR hg]; exact hlt n hn
    have h3 : (gap A)⁻¹ ≤ Real.exp x := by
      rw [← Real.exp_log (inv_pos.2 hg)]; exact Real.exp_le_exp.2 (le_max_right _ _)
    linarith
  have h1 := hF x ((le_max_left _ _).trans (le_max_left _ _)) R hmemR hnoR
  have hprime : R.toFinset.filter Nat.Prime = ∅ := by
    refine Finset.filter_false_of_mem fun n hn => ?_
    exact (hA n (Multiset.mem_of_le hRA (Multiset.mem_toFinset.1 hn))).2.1
  have hpp : primePart x R = 0 := by rw [primePart, hprime, Finset.sum_empty]
  have hmR : mass R = compositePart R := by rw [mass_eq_parts, hprime, Finset.sum_empty, add_zero]
  rw [hm]
  have := best_le_one A
  have : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  nlinarith

end Erdos312UnitFractions
