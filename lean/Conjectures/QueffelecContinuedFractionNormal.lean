import Conjectures.QueffelecContinuedFractionNormal.Minimal
import Conjectures.QueffelecContinuedFractionNormal.Sharp

/-!
# Normal continued fractions with sparse digits and linear block complexity

This is the formalization of `results/queffelec-continued-fraction-normal`. The definitions are in
`Defs.lean`: `digit b x i` is a base-`b` digit, `partialQuotient x i` a partial quotient,
`NormalCF x` says that every nonempty word of positive integers has its Gauss frequency, and
`complexity b x n` counts the different blocks of length `n` in the base-`b` digits.

* `continuum_many`: for `b ≥ 2`, `2 ≤ θ ≤ 5 / 2` and a monotone unbounded `A` there are continuum
  many numbers with all properties in the theorem of `PROOF.md`.
* `mk_solutions_with_stages`: the same with the block counts of display (14) and with large drops
  between successive gaps.
* `two_le_limsup_of_gap_drops`: the upper limit of `p(n) / n` is at least two for every expansion
  with digits `0` and `1` whose gaps tend to infinity and have such drops.
* `exists_decimal`: the decimal example in `README.md`.
* `succ_le_complexity`: irrational numbers have at least `n + 1` blocks of length `n`.
* `limsup_eq_top_of_highPowers` and `limsup_eq_top_of_density`: the theorem of `LOWER.md`.
* `Word.structure`: the word lemma of `LOWER.md`.
* `limitSet_minimal`: the corollary of `LOWER.md`.

No cited theorem is assumed. The almost everywhere normality is proved in `Maximal.lean`,
`Ergodic.lean` and `Key.lean`. The theorem of Ormes and Pavlov is replaced by direct counts in
`WordLemma.lean` and `Minimal.lean`, and the theorem of Vandehey by the special case in
`Transfer.lean`. The computability statement at the end of the theorem of `PROOF.md` is not covered.
-/

namespace QueffelecContinuedFractionNormal

open Filter

/-- Queffélec's question. Let `b ≥ 2`, `2 ≤ θ ≤ 5 / 2`, and let `A` be monotone and unbounded. The
set of the following numbers `x` in `(0, 1)` has the cardinality of the continuum. The number `x` is
a Liouville number and continued fraction normal. Its base-`b` digits are `0` and `1`, the gaps
between the ones tend to infinity, and for all large `M` there are at most `A M` ones among the
first `M` digits. The subsequential limits of `p(n) / n` are exactly the points of `[1, θ]`. -/
theorem continuum_many {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2) {A : ℕ → ℕ}
    (hA : Monotone A) (hA' : ∀ K, ∃ i, K ≤ A i) :
    Cardinal.mk {x : ℝ | 0 < x ∧ x < 1 ∧ Liouville x ∧ NormalCF x ∧ (∀ i, digit b x i ≤ 1) ∧
      (∀ L, ∃ N, ∀ i j, N ≤ i → i < j → digit b x i = 1 → digit b x j = 1 → L ≤ j - i) ∧
      (∃ N, ∀ M, N ≤ M → ((Finset.range M).filter fun i => digit b x i = 1).card ≤ A M) ∧
      ∀ y : ℝ, (∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => (complexity b x (s i) : ℝ) / s i) atTop (nhds y)) ↔
          1 ≤ y ∧ y ≤ θ} = Cardinal.continuum :=
  mk_solutions hb h1 h2 hA hA'

open Filter

/-- The frequency in `NormalCF` is the Gauss measure of the cylinder of the word. -/
theorem NormalCF.tendsto_mu {x : ℝ} (hx : NormalCF x) {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ)
    (hw : ∀ j, 0 < w j) : ∃ S : ℕ → Finset ℕ, (∀ n i, i ∈ S n ↔ i < n ∧ Occurs x w i) ∧
      Tendsto (fun n => ((S n).card : ℝ) / n) atTop
        (nhds (mu (cyl (List.ofFn w))).toReal) := by
  classical
  have h1 : Pos (List.ofFn w) := by
    intro a ha
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' w a).1 ha
    exact hw j
  refine ⟨fun n => (Finset.range n).filter fun i => Occurs x w i, fun n i => by simp, ?_⟩
  rw [mu_cyl h1, ENNReal.toReal_ofReal (gm_nonneg _)]
  exact hx k hk w hw

/-- Continued fraction normal numbers are irrational. -/
theorem NormalCF.irrational {x : ℝ} (hx : NormalCF x) : Irrational x := by
  have h := (normal_fract hx).1.2.2
  rw [Int.fract] at h
  simpa using h.add_intCast ⌊x⌋

/-- The case `θ = 2` in base ten with at most `log log M` ones, as stated in `README.md`. -/
theorem exists_decimal : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ NormalCF x ∧ (∀ i, digit 10 x i ≤ 1) ∧
    (∀ᶠ M : ℕ in atTop, (((Finset.range M).filter fun i => digit 10 x i = 1).card : ℝ) ≤
      Real.log (Real.log M)) ∧
    (∀ n, n + 1 ≤ complexity 10 x n) ∧
    limsup (fun n => (((complexity 10 x n : ℝ) / n : ℝ) : EReal)) atTop = 2 := by
  have hlog : Tendsto (fun M : ℕ => Real.log (Real.log M)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hA : Monotone fun M : ℕ => ⌊Real.log (Real.log (max M 3 : ℕ))⌋₊ := by
    intro M N h
    have h1 : (3 : ℝ) ≤ (max M 3 : ℕ) := by exact_mod_cast le_max_right M 3
    have h2 : ((max M 3 : ℕ) : ℝ) ≤ (max N 3 : ℕ) := by exact_mod_cast max_le_max_right 3 h
    exact Nat.floor_le_floor (Real.log_le_log (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) h2))
  have hA' : ∀ K, ∃ i, K ≤ ⌊Real.log (Real.log (max i 3 : ℕ))⌋₊ := by
    intro K
    obtain ⟨i, h1, h2⟩ := ((hlog.eventually_ge_atTop (K : ℝ)).and (eventually_ge_atTop 3)).exists
    exact ⟨i, Nat.le_floor (by rwa [max_eq_left h2])⟩
  obtain ⟨x, ⟨h0, h1, hL, hN, hd, -, ⟨N, hc⟩, -⟩, -, hs⟩ :=
    exists_liminf_limsup (b := 10) (by norm_num) (θ := 2) le_rfl (by norm_num) hA hA'
  refine ⟨x, h0, h1, hN, hd, ?_, succ_le_complexity (by norm_num) hL.irrational,
    by exact_mod_cast hs⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 3,
    hlog.eventually_ge_atTop (0 : ℝ)] with M h2 h3 h4
  have h5 : _ ≤ ⌊Real.log (Real.log (max M 3 : ℕ))⌋₊ := hc M h2
  rw [max_eq_left h3] at h5
  exact (Nat.cast_le.2 h5).trans (Nat.floor_le h4)

example : digit 10 (1 / 4) 0 = 2 := by
  have h : Int.fract ((1 : ℝ) / 4) = 1 / 4 := Int.fract_eq_self.2 (by norm_num)
  simp only [digit, pow_zero, one_mul, h]
  exact (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)

example : digit 10 (1 / 4) 1 = 5 := by
  have h : Int.fract (((10 : ℕ) : ℝ) ^ 1 * (1 / 4)) = 1 / 2 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  rw [digit, h]
  exact (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)

example : partialQuotient (2 / 7) 0 = 3 := by
  have h : Int.fract ((2 : ℝ) / 7) = 2 / 7 := Int.fract_eq_self.2 (by norm_num)
  simp only [partialQuotient, Function.iterate_zero, id, h]
  exact (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)

example : partialQuotient (2 / 7) 1 = 2 := by
  have h : Int.fract ((2 : ℝ) / 7) = 2 / 7 := Int.fract_eq_self.2 (by norm_num)
  have h2 : Int.fract ((2 / 7 : ℝ)⁻¹) = 1 / 2 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 3, by norm_num⟩
  simp only [partialQuotient, Function.iterate_one, gauss, h, h2]
  exact (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)

example : endpoint ![2, 3] 1 = 4 / 9 ∧ endpoint ![2, 3] 0 = 3 / 7 := by
  constructor <;> simp [endpoint, List.ofFn_succ] <;> norm_num

end QueffelecContinuedFractionNormal
