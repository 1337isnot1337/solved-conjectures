import Conjectures.ErdosSymmetricRootCounts.Upper
import Conjectures.ErdosSymmetricRootCounts.Below
import Conjectures.ErdosSymmetricRootCounts.Critical
import Conjectures.ErdosSymmetricRootCounts.Super
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Erdős's question on symmetric root counts: sharp bounds

The supremum of `‖P (cos θ)‖ / max_{[-1,1]} ‖P‖` over nonzero polynomials of degree at most `n`
with more than `2 d t / π` roots at distance `t / n` from `θ`, for every `t₁ < t < R`, is of order
`1` for `d < 1`, `R ^ (-1/2)` for `d = 1`, and `R ^ (-1/2) * exp (-(K d * R))` for `d > 1`, when
`R` is large and `R * sqrt R ≤ n`.

The positive answer to the question, and the counterexample when scales are skipped, are in
`Conjectures.ErdosSymmetricRootCounts.Basic`.
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real MeasureTheory
open scoped Classical

/-! ### The three orders -/

/-- The order of magnitude of the supremum. -/
noncomputable def peakScale (d R : ℝ) : ℝ :=
  if d < 1 then 1 else
    let u := π / (4 * d)
    let K := 2 * d / π * log (cos u / sin u)
    exp (-(K * R)) / sqrt R

lemma peakScale_of_one_le {d : ℝ} (hd : 1 ≤ d) (R : ℝ) :
    peakScale d R = exp (-(rate d * R)) / sqrt R := by
  rw [peakScale, ite_eq_right (not_lt.2 hd)]
  rfl

lemma rate_one : rate 1 = 0 := by
  have h : sin (π / 4) ≠ 0 := by
    rw [sin_pi_div_four]
    positivity
  have e : cos (π / 4) = sin (π / 4) := by rw [cos_pi_div_four, sin_pi_div_four]
  simp only [rate, mul_one]
  rw [e, div_self h, log_one, mul_zero]

/-! ### The examples -/

/-- **The examples.** For large `R` and every degree `n ≥ R ^ (3/2)` there are `n` distinct points
of `(-1,1)`, more than `2 d t / π` of them *strictly* inside every window centred at `π / 2`,
whose monic polynomial has a central value of the stated order. -/
theorem sharp_examples {d t₁ : ℝ} (hd : 0 < d) (ht₁ : 0 < t₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, t₁ < R₀ ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ,
      R * sqrt R ≤ n → ∃ S : Finset ℝ, S.card = n ∧ (∀ s ∈ S, s ∈ Set.Ioo (-1 : ℝ) 1) ∧
        (∀ t, t₁ < t → t < R →
          2 * d * t / π < ((S.filter fun s => |s| < sin (t / n)).card : ℝ)) ∧
        HasCombinedCount (rootPoly S) n (π / 2) d t₁ R ∧
        c * peakScale d R * intervalNorm (rootPoly S) ≤ ‖(rootPoly S).eval 0‖ := by
  have finish : ∀ (n : ℕ) (R c : ℝ), 1 ≤ R → R * sqrt R ≤ n → 0 < c →
      Example n (2 * d / π) t₁ ⌈2 * d / π * R⌉₊ c →
      ∃ S : Finset ℝ, S.card = n ∧ (∀ s ∈ S, s ∈ Set.Ioo (-1 : ℝ) 1) ∧
        (∀ t, t₁ < t → t < R →
          2 * d * t / π < ((S.filter fun s => |s| < sin (t / n)).card : ℝ)) ∧
        HasCombinedCount (rootPoly S) n (π / 2) d t₁ R ∧
        c * intervalNorm (rootPoly S) ≤ ‖(rootPoly S).eval 0‖ := by
    intro n R c hR1 hn hc ⟨S, hcard, hin, hlad, hgood⟩
    have hRn : R ≤ n := by
      refine le_trans (le_mul_of_one_le_right (by linarith) ?_) hn
      rwa [one_le_sqrt]
    exact ⟨S, hcard, hin, strict_count_of_ladder hin hd ht₁ hRn hlad,
      count_of_ladder hin hd ht₁ hRn hlad, intervalNorm_rootPoly_le hc hgood⟩
  have h32 : ∀ R : ℝ, 121 ≤ R → 11 * R ≤ R * sqrt R := by
    intro R hR
    have h1 : 11 ≤ sqrt R := by
      rw [le_sqrt (by norm_num) (by linarith)]
      linarith
    rw [mul_comm 11]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  rcases lt_trichotomy d 1 with h | h | h
  · obtain ⟨c, hc, n₀, hex⟩ := example_below hd h ht₁
    refine ⟨c, hc, max (t₁ + 1) (max 121 n₀), lt_of_lt_of_le (lt_add_one _) (le_max_left _ _),
      le_trans (by norm_num) (le_trans (le_max_left (121 : ℝ) n₀) (le_max_right _ _)),
      fun R hR n hn => ?_⟩
    simp only [max_le_iff] at hR
    obtain ⟨_, h121, hn₀⟩ := hR
    have h11 := (h32 R h121).trans hn
    have hnn : n₀ ≤ n := by exact_mod_cast (show (n₀ : ℝ) ≤ n by linarith)
    have := finish n R c (by linarith) hn hc (hex n hnn R (by linarith) (by linarith))
    simpa only [peakScale, ite_eq_left h, mul_one] using this
  · obtain ⟨c, hc, hex⟩ := example_critical ht₁
    refine ⟨c, hc, max (t₁ + 1) 121, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _),
      le_trans (by norm_num) (le_max_right _ _), fun R hR n hn => ?_⟩
    simp only [max_le_iff] at hR
    obtain ⟨_, h121⟩ := hR
    have h11 := (h32 R h121).trans hn
    have hR0 : 0 < R := by linarith
    have hex' := hex R (by linarith) n (by linarith)
    have e : (2 : ℝ) / π = 2 * d / π := by rw [h, mul_one]
    rw [e] at hex'
    have := finish n R (c / sqrt R) (by linarith) hn (div_pos hc (sqrt_pos.2 hR0)) hex'
    have e2 : c * peakScale d R = c / sqrt R := by
      rw [peakScale_of_one_le h.ge, h, rate_one, zero_mul, neg_zero, exp_zero, mul_one_div]
    rwa [e2]
  · obtain ⟨c, hc, R₁, hex⟩ := example_super h ht₁
    refine ⟨c, hc, max (t₁ + 1) (max 1 R₁), lt_of_lt_of_le (lt_add_one _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _), fun R hR n hn => ?_⟩
    simp only [max_le_iff] at hR
    obtain ⟨_, h1, hR1⟩ := hR
    have hR0 : 0 < R := by linarith
    have := finish n R _ h1 hn (div_pos (mul_pos hc (exp_pos _)) (sqrt_pos.2 hR0))
      (hex R hR1 n hn)
    rwa [peakScale_of_one_le h.le, mul_div_assoc']

/-! ### The supremum -/

/-- The normalized values `‖P (cos θ)‖ / ‖P‖` over the admissible polynomials and centres. -/
def peakRatios (admissible : ℂ[X] → ℝ → Prop) (n : ℕ) : Set ℝ :=
  {r | ∃ (P : ℂ[X]) (θ : ℝ), P ≠ 0 ∧ P.natDegree ≤ n ∧ θ ∈ Set.Ioo 0 π ∧ admissible P θ ∧
    r = ‖P.eval (cos θ : ℂ)‖ / intervalNorm P}

/-- The extremum `B n`; it is `0` for an empty class. -/
noncomputable def peakSup (admissible : ℂ[X] → ℝ → Prop) (n : ℕ) : ℝ :=
  sSup (peakRatios admissible n)

/-- The literal condition: cosine endpoints at every scale. -/
def Literal (n : ℕ) (d t₁ R : ℝ) (P : ℂ[X]) (θ : ℝ) : Prop :=
  HasCombinedCount P n θ d t₁ R

/-- The condition when all angular windows are also required to fit in `[0, π]`. -/
def Fitting (n : ℕ) (d t₁ R : ℝ) (P : ℂ[X]) (θ : ℝ) : Prop :=
  HasCombinedCount P n θ d t₁ R ∧ R / min θ (π - θ) ≤ n

/-- The condition when each angular window is intersected with `[0, π]`. -/
def Clipped (n : ℕ) (d t₁ R : ℝ) (P : ℂ[X]) (θ : ℝ) : Prop :=
  ∀ t : ℝ, t₁ < t → t < R → 2 * d * t / π < (clippedCount P n θ t : ℝ)

/-- The three conventions. -/
def IsConvention (n : ℕ) (d t₁ R : ℝ) (admissible : ℂ[X] → ℝ → Prop) : Prop :=
  admissible = Literal n d t₁ R ∨ admissible = Fitting n d t₁ R ∨
    admissible = Clipped n d t₁ R

/-- Every convention implies the count of real angular lifts. -/
lemma IsConvention.liftCount {n : ℕ} {d t₁ R : ℝ} {A : ℂ[X] → ℝ → Prop}
    (hA : IsConvention n d t₁ R A) (hn : 1 ≤ n) (ht₁ : 0 < t₁) {P : ℂ[X]} {θ : ℝ} (h : A P θ) :
    ∀ t, t₁ < t → t < R → 2 * d * t / π < (liftCount P n θ t : ℝ) := by
  intro t ht htR
  have ht0 : 0 ≤ t := (ht₁.trans ht).le
  rcases hA with rfl | rfl | rfl
  · exact (h t ht htR).trans_le (by exact_mod_cast liftCount_mono_of_window P n θ t ht0)
  · exact (h.1 t ht htR).trans_le (by exact_mod_cast liftCount_mono_of_window P n θ t ht0)
  · exact (h t ht htR).trans_le (by exact_mod_cast clippedCount_le_liftCount P hn θ t)

lemma peakRatios_le_one (A : ℂ[X] → ℝ → Prop) (n : ℕ) : ∀ r ∈ peakRatios A n, r ≤ 1 := by
  rintro r ⟨P, θ, hP0, _, _, _, rfl⟩
  rw [div_le_one (intervalNorm_pos hP0)]
  exact le_intervalNorm P ⟨neg_one_le_cos θ, cos_le_one θ⟩

/-- The supremum is at most one, for every density. -/
theorem peakSup_le_one (A : ℂ[X] → ℝ → Prop) (n : ℕ) : peakSup A n ≤ 1 :=
  Real.sSup_le (peakRatios_le_one A n) zero_le_one

/-- **The upper bound at every degree**, for `d ≥ 1` and each convention. -/
theorem peakSup_le {n : ℕ} (hn : 1 ≤ n) {d t₁ R : ℝ} (hd : 1 ≤ d) (ht₁ : 0 < t₁) (hR : t₁ < R)
    {A : ℂ[X] → ℝ → Prop} (hA : IsConvention n d t₁ R A) :
    peakSup A n ≤ sqrt ((t₁ + 1 / (2 * d / π)) / R) * exp (d * t₁ - rate d * R) := by
  refine Real.sSup_le ?_ (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)
  rintro r ⟨P, θ, hP0, hP, _, hadm, rfl⟩
  rw [div_le_iff₀ (intervalNorm_pos hP0)]
  exact upper_bound hn hP0 hP hd ht₁ hR (hA.liftCount hn ht₁ hadm)

/-- The points strictly inside a window centred at `π / 2` are counted after clipping. -/
lemma card_le_clippedCount (S : Finset ℝ) {n : ℕ} {t : ℝ} (ht : 0 ≤ t / n)
    (htn : t / n ≤ π / 2) :
    (S.filter fun s => |s| < sin (t / n)).card ≤ clippedCount (rootPoly S) n (π / 2) t := by
  have hpi := pi_pos
  rw [clippedCount, rootPoly_roots, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun s hs => ?_)
  have hsin : sin (t / n) ≤ 1 := sin_le_one _
  have h1 := abs_lt.1 hs
  have h2 : -1 ≤ s ∧ s ≤ 1 := ⟨by linarith, by linarith⟩
  have h3 : -(t / n) ≤ arcsin s := by
    have := monotone_arcsin h1.1.le
    rwa [arcsin_neg, arcsin_sin (by linarith) htn] at this
  have h4 : arcsin s ≤ t / n := by
    have := monotone_arcsin h1.2.le
    rwa [arcsin_sin (by linarith) htn] at this
  refine ⟨Complex.ofReal_im _, π / 2 - arcsin s, ⟨max_le ?_ (by linarith),
    le_min ?_ (by linarith)⟩, ?_⟩
  · have := arcsin_le_pi_div_two s
    linarith
  · have := neg_pi_div_two_le_arcsin s
    linarith
  · rw [cos_pi_div_two_sub, sin_arcsin h2.1 h2.2, Complex.ofReal_re]

/-- **The two-sided estimate** for all three conventions. -/
theorem sharp_peakSup {d t₁ : ℝ} (hd : 0 < d) (ht₁ : 0 < t₁) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ t₁ < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, R * sqrt R ≤ n →
      ∀ A : ℂ[X] → ℝ → Prop, IsConvention n d t₁ R A →
        c * peakScale d R ≤ peakSup A n ∧ peakSup A n ≤ C * peakScale d R := by
  obtain ⟨c, hc, R₀, hR₀, hR₁, hex⟩ := sharp_examples hd ht₁
  set C : ℝ := max 1 (sqrt (t₁ + 1 / (2 * d / π)) * exp (d * t₁)) with hC
  refine ⟨c, C, R₀, hc, lt_of_lt_of_le one_pos (le_max_left _ _), hR₀,
    fun R hR n hn A hA => ?_⟩
  have hR1 : 1 ≤ R := hR₁.trans hR
  have hR0 : 0 < R := by linarith
  have htR : t₁ < R := hR₀.trans_le hR
  have hRn : R ≤ n := by
    refine le_trans (le_mul_of_one_le_right hR0.le ?_) hn
    rwa [one_le_sqrt]
  have hn0 : (0 : ℝ) < n := hR0.trans_le hRn
  have hn1 : 1 ≤ n := by exact_mod_cast (by exact_mod_cast hn0 : 0 < n)
  constructor
  · obtain ⟨S, hcard, hin, hstrict, hcount, hbound⟩ := hex R hR n hn
    have hP0 : rootPoly S ≠ 0 := (rootPoly_monic S).ne_zero
    have hadm : A (rootPoly S) (π / 2) := by
      rcases hA with rfl | rfl | rfl
      · exact hcount
      · refine ⟨hcount, ?_⟩
        have hpi2 := two_le_pi
        have e : min (π / 2) (π - π / 2) = π / 2 := by rw [sub_half, min_self]
        rw [e, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ π / 2 by linarith) hn0.le
        linarith
      · intro t ht htR'
        have ht0 : 0 ≤ t / n := div_nonneg (ht₁.trans ht).le hn0.le
        have htn : t / n ≤ π / 2 := by
          have : t / n ≤ 1 := (div_le_one hn0).2 (htR'.le.trans hRn)
          linarith [two_le_pi]
        exact (hstrict t ht htR').trans_le
          (by exact_mod_cast card_le_clippedCount S ht0 htn)
    have hmem : ‖(rootPoly S).eval (cos (π / 2) : ℂ)‖ / intervalNorm (rootPoly S) ∈
        peakRatios A n :=
      ⟨rootPoly S, π / 2, hP0, (rootPoly_natDegree S).trans_le hcard.le,
        ⟨by positivity, half_lt_self pi_pos⟩, hadm, rfl⟩
    refine le_trans ?_ (le_csSup ⟨1, peakRatios_le_one A n⟩ hmem)
    rw [le_div_iff₀ (intervalNorm_pos hP0), cos_pi_div_two, Complex.ofReal_zero]
    exact hbound
  · rcases lt_or_ge d 1 with h | h
    · rw [peakScale, ite_eq_left h, mul_one]
      exact (peakSup_le_one A n).trans (le_max_left _ _)
    · refine (peakSup_le hn1 h ht₁ htR hA).trans ?_
      rw [peakScale_of_one_le h, sqrt_div' _ hR0.le, sub_eq_add_neg, exp_add]
      have e : sqrt (t₁ + 1 / (2 * d / π)) / sqrt R * (exp (d * t₁) * exp (-(rate d * R))) =
          sqrt (t₁ + 1 / (2 * d / π)) * exp (d * t₁) * (exp (-(rate d * R)) / sqrt R) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (exp_pos _).le (sqrt_nonneg _))

/-- **The sharp order of the central value**, with the examples made explicit. -/
theorem sharp_peak_order (t₁ d : ℝ) (ht : 0 < t₁) (hd : 0 < d) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ t₁ < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∀ n : ℕ, 0 < n → ∀ P : ℂ[X], P ≠ 0 → P.natDegree ≤ n →
        ∀ θ : ℝ, θ ∈ Set.Ioo 0 π → HasCombinedCount P n θ d t₁ R →
          ‖P.eval (cos θ : ℂ)‖ ≤ C * peakScale d R * intervalNorm P) ∧
      (∀ n : ℕ, R * sqrt R ≤ (n : ℝ) →
        ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ P.roots.Nodup ∧
          (∀ z ∈ P.roots, z.im = 0 ∧ z.re ∈ Set.Ioo (-1) 1) ∧
          HasCombinedCount P n (π / 2) d t₁ R ∧
          c * peakScale d R * intervalNorm P ≤ ‖P.eval 0‖) := by
  obtain ⟨c, hc, R₀, hR₀, _, hex⟩ := sharp_examples hd ht
  set C : ℝ := max 1 (sqrt (t₁ + 1 / (2 * d / π)) * exp (d * t₁)) with hC
  refine ⟨c, C, R₀, hc, lt_of_lt_of_le one_pos (le_max_left _ _), hR₀,
    fun R hR => ⟨fun n hn P hP0 hP θ _ hcount => ?_, fun n hn => ?_⟩⟩
  · have htR : t₁ < R := hR₀.trans_le hR
    have hR0 : 0 < R := ht.trans htR
    rcases lt_or_ge d 1 with h | h
    · rw [peakScale, ite_eq_left h, mul_one]
      exact (le_intervalNorm P ⟨neg_one_le_cos θ, cos_le_one θ⟩).trans
        (le_mul_of_one_le_left (intervalNorm_nonneg P) (le_max_left _ _))
    · have hA : IsConvention n d t₁ R (Literal n d t₁ R) := Or.inl rfl
      refine (upper_bound hn hP0 hP h ht htR (hA.liftCount hn ht hcount)).trans
        (mul_le_mul_of_nonneg_right ?_ (intervalNorm_nonneg P))
      rw [peakScale_of_one_le h, sqrt_div' _ hR0.le, sub_eq_add_neg, exp_add]
      have e : sqrt (t₁ + 1 / (2 * d / π)) / sqrt R * (exp (d * t₁) * exp (-(rate d * R))) =
          sqrt (t₁ + 1 / (2 * d / π)) * exp (d * t₁) * (exp (-(rate d * R)) / sqrt R) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (exp_pos _).le (sqrt_nonneg _))
  · obtain ⟨S, hcard, hin, _, hcount, hbound⟩ := hex R hR n hn
    refine ⟨rootPoly S, rootPoly_monic S, (rootPoly_natDegree S).trans hcard, ?_, ?_, hcount,
      hbound⟩
    · rw [rootPoly_roots]
      exact S.nodup.map Complex.ofReal_injective
    · intro z hz
      rw [rootPoly_roots, Multiset.mem_map] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨Complex.ofReal_im _, hin s hs⟩

/-! ### Two further claims -/

/-- Below density one and for large `t₁`, the even Chebyshev polynomial itself qualifies at the
centre, with ratio one. -/
theorem chebyshev_qualifies {m n : ℕ} (hn : n = 2 * m) (hm : 1 ≤ m) {d t₁ R : ℝ} (hd1 : d < 1)
    (ht₁ : π / (2 * (1 - d)) ≤ t₁) (_hd : 0 ≤ d) (hR : R ≤ n * (π / 2)) :
    HasCombinedCount (Chebyshev.T ℂ n) n (π / 2) d t₁ R ∧
      ‖(Chebyshev.T ℂ n).eval (cos (π / 2) : ℂ)‖ = intervalNorm (Chebyshev.T ℂ n) := by
  have hpi := pi_pos
  have h1d : 0 < 1 - d := sub_pos.2 hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm : (n : ℝ) = 2 * m := by exact_mod_cast hn
  constructor
  swap
  · rw [intervalNorm_chebyshev, chebyshev_eval_cos, Complex.norm_real, Real.norm_eq_abs]
    have e : (n : ℝ) * (π / 2) = m * π := by rw [hnm]; ring
    rw [e, cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
  intro t ht htR
  have ht1 : 0 < π / (2 * (1 - d)) := by positivity
  have ht0 : 0 < t := ht1.trans (ht₁.trans_lt ht)
  set k := ⌊t / π + 1 / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t / π + 1 / 2 := Nat.floor_le (by positivity)
  have hk2 : t / π + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have htn : t / n ≤ π / 2 := by
    rw [div_le_iff₀ hn0, mul_comm]
    exact htR.le.trans hR
  have hkm : k ≤ m := by
    have h1 : t / π ≤ m := by
      rw [div_le_iff₀ hpi]
      have e : (n : ℝ) * (π / 2) = m * π := by rw [hnm]; ring
      linarith
    exact Nat.lt_succ_iff.1 (by
      exact_mod_cast (show (k : ℝ) < m + 1 by linarith))
  -- the `k` roots on either side of the centre
  set ρ : ℕ → ℝ := fun j => sin ((j + 1 / 2) * π / n) with hρ
  have hang : ∀ j < k, (j + 1 / 2) * π / n ≤ t / n ∧ 0 < (j + 1 / 2) * π / n := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have h2 : (j + 1 / 2) * π ≤ t := by
      have h3 : (j : ℝ) + 1 / 2 ≤ t / π := by linarith
      rwa [le_div_iff₀ hpi] at h3
    exact ⟨div_le_div_of_nonneg_right h2 hn0.le, by positivity⟩
  have hρ0 : ∀ j < k, 0 < ρ j ∧ ρ j ≤ sin (t / n) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hang j hj
    exact ⟨sin_pos_of_pos_of_lt_pi h2 (by linarith),
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) htn h1⟩
  have hinj : Set.InjOn ρ (Finset.range k) := by
    intro i hi j hj e
    rw [Finset.coe_range] at hi hj
    have hmem : ∀ l < k, (l + 1 / 2) * π / n ∈ Set.Icc (-(π / 2)) (π / 2) := fun l hl =>
      ⟨by linarith [(hang l hl).2], (hang l hl).1.trans htn⟩
    have h1 := injOn_sin (hmem i hi) (hmem j hj) e
    rw [div_left_inj' hn0.ne', mul_left_inj' hpi.ne', add_left_inj] at h1
    exact_mod_cast h1
  set F : Finset ℝ := (Finset.range k).image ρ ∪ (Finset.range k).image (fun j => -ρ j) with hF
  have hFcard : F.card = 2 * k := by
    rw [hF, Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj,
      Finset.card_image_of_injOn, Finset.card_range, two_mul]
    · exact fun i hi j hj e => hinj hi hj (neg_inj.1 e)
    · rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 ha'
      linarith [(hρ0 i (Finset.mem_range.1 hi)).1, (hρ0 j (Finset.mem_range.1 hj)).1]
  have hroot : ∀ x ∈ F, (Chebyshev.T ℂ n).eval (x : ℂ) = 0 ∧
      x ∈ Set.Icc (-sin (t / n)) (sin (t / n)) := by
    have hz : ∀ j < k, ∀ θ : ℝ, (θ = π / 2 - (j + 1 / 2) * π / n ∨
        θ = π / 2 + (j + 1 / 2) * π / n) → (Chebyshev.T ℂ n).eval (cos θ : ℂ) = 0 := by
      intro j _ θ hθ
      rw [chebyshev_eval_cos, Complex.ofReal_eq_zero]
      have e : (n : ℝ) * θ = m * π - (j + 1 / 2) * π ∨
          (n : ℝ) * θ = m * π + (j + 1 / 2) * π := by
        have e1 : (n : ℝ) * (π / 2) = m * π := by rw [hnm]; ring
        have e2 : (n : ℝ) * ((j + 1 / 2) * π / n) = (j + 1 / 2) * π :=
          mul_div_cancel₀ _ hn0.ne'
        rcases hθ with rfl | rfl
        · left
          rw [mul_sub, e1, e2]
        · right
          rw [mul_add, e1, e2]
      have h0 : cos ((j + 1 / 2) * π) = 0 := by
        rw [cos_eq_zero_iff]
        exact ⟨j, by push_cast; ring⟩
      have h1 : sin (m * π) = 0 := sin_nat_mul_pi m
      rcases e with e | e <;> rw [e]
      · rw [cos_sub, h0, h1]
        ring
      · rw [cos_add, h0, h1]
        ring
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h <;>
      have hj' := Finset.mem_range.1 hj <;>
      have h0 := hρ0 j hj'
    · refine ⟨?_, by linarith, h0.2⟩
      rw [show ρ j = cos (π / 2 - (j + 1 / 2) * π / n) by rw [cos_pi_div_two_sub]]
      exact hz j hj' _ (Or.inl rfl)
    · refine ⟨?_, by linarith [h0.2], by linarith⟩
      rw [show -ρ j = cos (π / 2 + (j + 1 / 2) * π / n) by
        rw [add_comm, cos_add_pi_div_two]]
      exact hz j hj' _ (Or.inr rfl)
  have hne : Chebyshev.T ℂ n ≠ 0 := by
    intro h
    have := intervalNorm_chebyshev n
    rw [h] at this
    have h0 : intervalNorm (0 : ℂ[X]) ≤ 0 := intervalNorm_le _ fun x _ => by simp
    linarith
  have hcount : F.card ≤ windowCount (Chebyshev.T ℂ n) n (π / 2) t := by
    have hsin : 0 ≤ sin (t / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hle : F.val.map (fun x : ℝ => (x : ℂ)) ≤
        (Chebyshev.T ℂ n).roots.filter fun z : ℂ =>
          z.im = 0 ∧ z.re ∈ Set.uIcc (cos (π / 2 - t / (n : ℝ))) (cos (π / 2 + t / (n : ℝ))) := by
      rw [Multiset.le_iff_subset (F.nodup.map Complex.ofReal_injective)]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨h1, h2⟩ := hroot x hx
      refine Multiset.mem_filter.2 ⟨(mem_roots hne).2 h1, Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re, cos_pi_div_two_sub, add_comm (π / 2), cos_add_pi_div_two,
        Set.uIcc_of_ge (by linarith)]
      exact h2
    have := Multiset.card_le_card hle
    rwa [Multiset.card_map] at this
  have h2k : 2 * d * t / π < (F.card : ℝ) := by
    rw [hFcard]
    push_cast
    have h1 : π / (2 * (1 - d)) < t := ht₁.trans_lt ht
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : 2 * d * t / π < 2 * (t / π + 1 / 2) - 2 := by
      have e : 2 * (t / π + 1 / 2) - 2 = (2 * t - π) / π := by
        field_simp
        ring
      rw [e, div_lt_div_iff_of_pos_right hpi]
      linarith
    linarith
  exact h2k.trans_le (by exact_mod_cast hcount)

/-- The integral of the derivative profile of the potential above the Chebyshev density,
`∫₀¹ H = 2 p artanh q` with `p = sin γ`, `q = cos γ`, `artanh q = log (cot (γ / 2))`. -/
theorem integral_profile {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (π / 2)) :
    IntervalIntegrable (hfun (sin γ)) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, hfun (sin γ) y = 2 * sin γ * log (cos (γ / 2) / sin (γ / 2)) := by
  have hpi := pi_pos
  set p := sin γ with hp
  have hp0 : 0 < p := sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2])
  have hp1 : p < 1 := by
    rw [hp, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hγ.1]) le_rfl hγ.2
  have piece : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ y ∈ Set.Ioo a b, y ≠ p) →
      IntervalIntegrable (hfun p) volume a b ∧ ∫ y in a..b, hfun p y = phi a p - phi b p := by
    intro a b ha hab hb hne
    have hc : ContinuousOn (fun y => -phi y p) (Set.Icc a b) :=
      ((continuousOn_phi_y hp0 hp1).mono (Set.Icc_subset_Icc ha hb)).neg
    have hder : ∀ y ∈ Set.Ioo a b, HasDerivAt (fun y => -phi y p) (hfun p y) y := by
      intro y hy
      have := (hasDerivAt_phi_y hp0 hp1 (ha.trans_lt hy.1) (hy.2.trans_le hb) (hne y hy)).neg
      rwa [neg_neg] at this
    have hint : IntervalIntegrable (hfun p) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hc hder
        fun y hy => hfun_nonneg hp0.le (ha.trans hy.1.le)
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hder hint]
    ring
  obtain ⟨i1, e1⟩ := piece 0 p le_rfl hp0.le hp1.le fun y hy => hy.2.ne
  obtain ⟨i2, e2⟩ := piece p 1 hp0.le hp1.le le_rfl fun y hy => hy.1.ne'
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, phi_one hp0 hp1,
    sub_zero, sub_add_cancel, hp, phi_zero hγ]

/-! ### Further formulas -/

/-- `csc 2u + cot 2u = cot u`, in logarithmic `arcosh` form. -/
lemma arcosh_csc_two_mul {u : ℝ} (hu0 : 0 < u) (hu : u ≤ π / 4) :
    arcosh (sin (2 * u))⁻¹ = log (cos u / sin u) := by
  have hpi := pi_pos
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < sin (2 * u) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2c : 0 ≤ cos (2 * u) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have e : (sin (2 * u))⁻¹ ^ 2 - 1 = (cos (2 * u) / sin (2 * u)) ^ 2 := by
    have := sin_sq_add_cos_sq (2 * u)
    have h3 := h2.ne'
    field_simp
    linear_combination -this
  rw [arcosh, e, sqrt_sq (div_nonneg h2c h2.le)]
  congr 1
  rw [sin_two_mul, cos_two_mul]
  have h3 := hs.ne'
  have h4 := hc.ne'
  field_simp
  ring

/-- The two forms of the rate in the theorem: `K(d) = κ arcosh (csc (π / (2 d)))`. -/
theorem rate_eq_arcosh {d : ℝ} (hd : 1 ≤ d) :
    rate d = 2 * d / π * arcosh (sin (π / (2 * d)))⁻¹ := by
  have hpi := pi_pos
  have hd0 : 0 < d := by linarith
  have h1 : π / (4 * d) ≤ π / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have e : π / (2 * d) = 2 * (π / (4 * d)) := by
    field_simp
    ring
  rw [e, arcosh_csc_two_mul (by positivity) h1]
  rfl

/-- `artanh (cos γ) = log (cot (γ / 2))`. -/
theorem artanh_cos {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 π) :
    artanh (cos γ) = log (cos (γ / 2) / sin (γ / 2)) := by
  have hpi := pi_pos
  have hs : 0 < sin (γ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hγ.1]) (by linarith [hγ.2])
  have hc : 0 < cos (γ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have e : cos γ = 2 * cos (γ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    ring_nf
  have e2 : (1 + cos γ) / (1 - cos γ) = (cos (γ / 2) / sin (γ / 2)) ^ 2 := by
    have h1 : 1 - cos γ = 2 * sin (γ / 2) ^ 2 := by
      rw [e, cos_sq']
      ring
    have h2 : 1 + cos γ = 2 * cos (γ / 2) ^ 2 := by rw [e]; ring
    rw [h1, h2, div_pow, mul_div_mul_left _ _ two_ne_zero]
  rw [artanh, e2, sqrt_sq (div_pos hc hs).le]

/-- The sharper bound `|Q x| ≤ 1 + m ε` on the negative side of the critical construction. -/
theorem mixed_bound_neg {h : ℕ} {ε x : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε' : ε < 1 / (2 * h))
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x < 0) :
    2 ^ (2 * h) * prodDist (mixed h ε) x ≤ 1 + (2 * h + 1 : ℕ) * ε := by
  have he := evenZero_facts hh
  have ho := oddZero_facts h
  have hTo : |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval x| =
      2 ^ (2 * h) * (|x| * ((∏ j ∈ Finset.range h, |x - oddZero h j|) *
        ∏ j ∈ Finset.range h, |x + oddZero h j|)) := by
    rw [abs_chebyshev_odd, oddZeros, prodDist_symm_split ho.1 ho.2]
  rw [prodDist_mixed hh hε hε']
  have h1 : ∏ j ∈ Finset.range h, |x - evenZero h j| ≤
      ∏ j ∈ Finset.range h, |x - oddZero h j| := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have h2 := evenZero_lt_oddZero hj
    have h3 := he.2 j hj
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  set Y := (∏ j ∈ Finset.range h, |x - oddZero h j|) *
    ∏ j ∈ Finset.range h, |x + oddZero h j| with hY
  have hY0 : 0 ≤ Y := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have h2' : 2 ^ (2 * h) * (|x + ε| * ((∏ j ∈ Finset.range h, |x - evenZero h j|) *
      ∏ j ∈ Finset.range h, |x + oddZero h j|)) ≤ |x + ε| * (2 ^ (2 * h) * Y) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  refine h2'.trans ?_
  have h4 : |x| * (2 ^ (2 * h) * Y) ≤ 1 := by
    have := Polynomial.Chebyshev.abs_eval_T_real_le_one ((2 * h + 1 : ℕ) : ℤ) (abs_le.2 hx)
    rw [hTo, mul_left_comm] at this
    exact this
  have h5 := abs_chebyshev_odd_le h hx
  have hax : 0 < |x| := abs_pos.2 hx0.ne
  have h6 : 2 ^ (2 * h) * Y ≤ (2 * h + 1 : ℕ) := by
    rw [hTo, mul_left_comm, mul_comm ((2 * h + 1 : ℕ) : ℝ)] at h5
    exact le_of_mul_le_mul_left h5 hax
  have h7 : |x + ε| ≤ |x| + ε := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hε]
  have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (2 * h)) hY0)
  have h9 := mul_le_mul_of_nonneg_left h6 hε.le
  linarith [h8, h9, h4,
    show (|x| + ε) * (2 ^ (2 * h) * Y) =
      |x| * (2 ^ (2 * h) * Y) + ε * (2 ^ (2 * h) * Y) by ring,
    show ((2 * h + 1 : ℕ) : ℝ) * ε = ε * ((2 * h + 1 : ℕ) : ℝ) by ring]

/-- **Nested cells.** `c ρ^(3/2) ≤ σ(I) / σ(I') ≤ C ρ^(1/2)`. -/
theorem nested_cell_ratio {b m K : ℝ} {σ : ℝ → ℝ} (h : Dens b m K σ) {l r l' r' : ℝ}
    (hl' : b ≤ l') (hll : l' ≤ l) (hlr : l < r) (hrr : r ≤ r') (hr' : r' ≤ 1) :
    1 / (24 * K) * ((r - l) / (r' - l') * sqrt ((r - l) / (r' - l'))) *
        (∫ y in l'..r', σ y) ≤ ∫ y in l..r, σ y ∧
      ∫ y in l..r, σ y ≤
        24 * K * sqrt 2 * sqrt ((r - l) / (r' - l')) * ∫ y in l'..r', σ y := by
  have hbl : b ≤ l := hl'.trans hll
  have hlr' : l' < r' := by linarith
  have hr1 : r ≤ 1 := hrr.trans hr'
  have hK0 : 0 < K := lt_of_lt_of_le one_pos h.K1
  set ρ := (r - l) / (r' - l') with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by linarith)]
    linarith
  have hρe : ρ * (r' - l') = r - l := by rw [hρ, div_mul_cancel₀ _ (sub_pos.2 hlr').ne']
  have hr0 : 0 < r := h.b0.trans_lt (hbl.trans_lt hlr)
  have hr'0 : 0 < r' := hr0.trans_le hrr
  have hl1 : 0 < 1 - l := by linarith
  have hl'1 : 0 < 1 - l' := by linarith
  have hrb : 0 < r - b := by linarith
  have hr'b : 0 < r' - b := by linarith
  set W := m * (r - l) * sqrt (r - b) / (r * sqrt (1 - l)) with hW
  set W' := m * (r' - l') * sqrt (r' - b) / (r' * sqrt (1 - l')) with hW'
  have hm := h.m0
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact div_nonneg (mul_nonneg (mul_nonneg hm.le (by linarith)) (sqrt_nonneg _)) (by positivity)
  have hW'0 : 0 ≤ W' := by
    rw [hW']
    exact div_nonneg (mul_nonneg (mul_nonneg hm.le (by linarith)) (sqrt_nonneg _)) (by positivity)
  have a1 := h.mass_ge hbl hlr hr1
  have a2 := h.mass_le hbl hlr hr1
  have b1 := h.mass_ge hl' hlr' hr'
  have b2 := h.mass_le hl' hlr' hr'
  rw [← hW] at a1 a2
  rw [← hW'] at b1 b2
  set X := sqrt ((r - b) / (r' - b)) with hX
  set Y := (r' / r) * sqrt ((1 - l') / (1 - l)) with hY
  have e : W = ρ * X * Y * W' := by
    rw [hW, hW', hX, hY, sqrt_div hrb.le, sqrt_div hl'1.le, ← hρe]
    have h1 := (sqrt_pos.2 hr'b).ne'
    have h2 := (sqrt_pos.2 hl1).ne'
    have h3 := (sqrt_pos.2 hl'1).ne'
    have h4 := hr0.ne'
    have h5 := hr'0.ne'
    field_simp
  -- lower bound for `X * Y`
  have hXl : sqrt ρ ≤ X := by
    refine sqrt_le_sqrt ?_
    rw [le_div_iff₀ hr'b]
    have h1 := mul_le_mul_of_nonneg_right hρ1 (show 0 ≤ l' - b by linarith)
    have h2 : ρ * (r' - b) = ρ * (r' - l') + ρ * (l' - b) := by ring
    linarith
  have hY1 : 1 ≤ Y := by
    have h1 : 1 ≤ r' / r := (one_le_div hr0).2 hrr
    have h2 : 1 ≤ sqrt ((1 - l') / (1 - l)) := by
      rw [one_le_sqrt, one_le_div hl1]
      linarith
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ Y := mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
  -- upper bound for `X * Y`
  have hXY : X * Y ≤ sqrt 2 / sqrt ρ := by
    set A := r' / r with hA
    set B := (1 - l') / (1 - l) with hB
    have hA0 : 0 ≤ A := (div_pos hr'0 hr0).le
    have hB0 : 0 ≤ B := (div_pos hl'1 hl1).le
    have hA1 : A ≤ 1 / ρ := by
      rw [hA, div_le_div_iff₀ hr0 hρ0, one_mul]
      have h1 := mul_le_mul_of_nonneg_right hρ1 (h.b0.trans hl')
      have h2 : r' * ρ = ρ * (r' - l') + ρ * l' := by ring
      linarith
    have hB1 : B ≤ 1 / ρ := by
      rw [hB, div_le_div_iff₀ hl1 hρ0, one_mul]
      have h1 := mul_le_mul_of_nonneg_right hρ1 (show 0 ≤ 1 - r' by linarith)
      have h2 : (1 - l') * ρ = ρ * (r' - l') + ρ * (1 - r') := by ring
      linarith
    have h2 : (r - b) / (r' - b) * (r' / r) ≤ 1 := by
      rw [div_mul_div_comm, div_le_one (mul_pos hr'b hr0)]
      have h3 := mul_le_mul_of_nonneg_left hrr h.b0
      have h4 : (r - b) * r' = r * r' - b * r' := by ring
      have h5 : (r' - b) * r = r * r' - b * r := by ring
      linarith
    have key : ((r - b) / (r' - b)) * (A ^ 2 * B) ≤ 2 / ρ := by
      have h3 : A * B ≤ 2 / ρ := by
        rcases le_total (1 / 2) r with h6 | h6
        · have hA2 : A ≤ 2 := by
            rw [hA, div_le_iff₀ hr0]
            linarith
          exact (mul_le_mul hA2 hB1 hB0 zero_le_two).trans_eq (by ring)
        · have hB2 : B ≤ 2 := by
            rw [hB, div_le_iff₀ hl1]
            linarith [h.b0.trans hl']
          exact (mul_le_mul hA1 hB2 hB0 (by positivity)).trans_eq (by ring)
      have h7 : (r - b) / (r' - b) * (A ^ 2 * B) =
          ((r - b) / (r' - b) * A) * (A * B) := by ring
      rw [h7]
      exact (mul_le_mul h2 h3 (mul_nonneg hA0 hB0) zero_le_one).trans_eq (one_mul _)
    have h8 := sqrt_le_sqrt key
    rw [sqrt_mul (div_nonneg hrb.le hr'b.le), sqrt_mul (sq_nonneg A), sqrt_sq hA0,
      sqrt_div zero_le_two] at h8
    exact h8
  have hsρ : 0 < sqrt ρ := sqrt_pos.2 hρ0
  have lo : ρ * sqrt ρ * W' ≤ W := by
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hW'0
    calc ρ * sqrt ρ = ρ * sqrt ρ * 1 := (mul_one _).symm
      _ ≤ ρ * X * Y := mul_le_mul (mul_le_mul_of_nonneg_left hXl hρ0.le) hY1 zero_le_one
          (mul_nonneg hρ0.le (sqrt_nonneg _))
  have up : W ≤ sqrt 2 * sqrt ρ * W' := by
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hW'0
    have h1 := mul_le_mul_of_nonneg_left hXY hρ0.le
    have h2 : ρ * (sqrt 2 / sqrt ρ) = sqrt 2 * sqrt ρ := by
      rw [mul_div_assoc', div_eq_iff hsρ.ne', mul_assoc, mul_self_sqrt hρ0.le, mul_comm]
    rw [mul_assoc]
    exact h1.trans_eq h2
  constructor
  · have h1 : 1 / (24 * K) * (ρ * sqrt ρ) * (∫ y in l'..r', σ y) ≤
        1 / (24 * K) * (ρ * sqrt ρ) * (8 * K * W') :=
      mul_le_mul_of_nonneg_left b2 (mul_nonneg (by positivity)
        (mul_nonneg hρ0.le (sqrt_nonneg _)))
    have h2 : 1 / (24 * K) * (ρ * sqrt ρ) * (8 * K * W') = ρ * sqrt ρ * W' / 3 := by
      field_simp
      ring
    linarith
  · have h1 : 8 * K * W ≤ 8 * K * (sqrt 2 * sqrt ρ * W') :=
      mul_le_mul_of_nonneg_left up (by positivity)
    have h2 : 8 * K * (sqrt 2 * sqrt ρ * W') ≤
        8 * K * (sqrt 2 * sqrt ρ * (3 * ∫ y in l'..r', σ y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 (by positivity)) (by positivity)
    have h3 : 8 * K * (sqrt 2 * sqrt ρ * (3 * ∫ y in l'..r', σ y)) =
        24 * K * sqrt 2 * sqrt ρ * ∫ y in l'..r', σ y := by ring
    linarith

end ErdosSymmetricRootCounts
