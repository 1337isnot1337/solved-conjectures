import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Chebyshev-type lower bound for primes in `(n, 2n]`

Erdős' proof of Bertrand's postulate, keeping the primes of `(n, 2n]` instead of assuming
there are none, gives `#{p prime : n < p ≤ 2n} · Real.log (2n) ≥ n/4` for all large `n`.
This replaces the prime number theorem in the proof of display (9), which only needs
order `b / Real.log b` primes in `(b/2, b]`.
-/

namespace Erdos295UnitFractionLength

open Finset Filter Asymptotics

/-- The primes in `(n, 2n]`. -/
def bertrandPrimes (n : ℕ) : Finset ℕ := {p ∈ Ioc n (2 * n) | p.Prime}

/-- The primes of `Nat.centralBinom n` that are at most `2n/3` contribute at most
`(2n)^{√(2n)} 4^{2n/3}` (as in Mathlib's proof of Bertrand's postulate). -/
theorem prod_small_primes_le (n : ℕ) (n_pos : 0 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := by omega
  let S := {p ∈ range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ range (2 * n / 3 + 1), f x := by
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  change ∏ x ∈ range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    have : #(Icc 1 (Nat.sqrt (2 * n))) = Nat.sqrt (2 * n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [prod_const]
    refine pow_right_mono₀ n2_pos ((card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_Icc.mpr ⟨(mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      refine (pow_right_mono₀ (mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.1 hp).2.one_lt.le

/-- Erdős' upper bound for the central binomial coefficient, keeping the Bertrand primes. -/
theorem Nat.centralBinom_le_with_primes (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ #(bertrandPrimes n) := by
  let f x := x ^ n.centralBinom.factorization x
  have hsplit := prod_filter_mul_prod_filter_not (range (2 * n + 1)) (fun p => p ≤ 2 * n / 3)
    (f := f)
  have hA : {p ∈ range (2 * n + 1) | p ≤ 2 * n / 3} = range (2 * n / 3 + 1) := by
    ext p; simp only [mem_filter, mem_range]; omega
  rw [hA] at hsplit
  rw [← Nat.prod_pow_factorization_centralBinom n]
  change ∏ p ∈ range (2 * n + 1), f p ≤ _
  rw [← hsplit]
  apply mul_le_mul' (prod_small_primes_le n (by omega))
  set B := {p ∈ range (2 * n + 1) | ¬ p ≤ 2 * n / 3}
  have hPB : bertrandPrimes n ⊆ B := by
    intro p hp
    simp only [bertrandPrimes, mem_filter, mem_Ioc] at hp
    simp only [B, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * n / 3 < p := by omega
    omega
  calc ∏ p ∈ B, f p ≤ ∏ p ∈ B, (if p ∈ bertrandPrimes n then p else 1) := by
        refine prod_le_prod fun p hp => ?_
        simp only [B, mem_filter, mem_range] at hp
        split_ifs with hP
        · simp only [bertrandPrimes, mem_filter, mem_Ioc] at hP
          refine (pow_right_mono₀ hP.2.one_lt.le ?_).trans (pow_one p).le
          exact Nat.factorization_choose_le_one (by nlinarith)
        · dsimp only [f]
          by_cases hpr : p.Prime
          · have hle : p ≤ n := by
              by_contra h
              exact hP (by
                simp only [bertrandPrimes, mem_filter, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, hpr⟩)
            rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle (by omega),
              pow_zero]
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]
    _ = ∏ p ∈ bertrandPrimes n, p := by
        rw [prod_ite_mem, inter_eq_right.2 hPB]
    _ ≤ ∏ _p ∈ bertrandPrimes n, (2 * n) := by
        refine prod_le_prod fun p hp => ?_
        simp only [bertrandPrimes, mem_filter, mem_Ioc] at hp; exact hp.1.2
    _ = (2 * n) ^ #(bertrandPrimes n) := prod_const _

/-- The logarithmic form: `n Real.log 4 < Real.log n + √(2n) log(2n) + (2n/3) Real.log 4 + #P log(2n)`. -/
theorem log_form (n : ℕ) (n_large : 4 ≤ n) :
    (n : ℝ) * Real.log 4 < Real.log n + Nat.sqrt (2 * n) * Real.log (2 * n) + (2 * n / 3 : ℕ) * Real.log 4 +
      #(bertrandPrimes n) * Real.log (2 * n) := by
  have h1 := Nat.four_pow_lt_mul_centralBinom n n_large
  have h2 := Nat.centralBinom_le_with_primes n (by omega)
  have h3 : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ #(bertrandPrimes n)) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
  have h4 : ((4 ^ n : ℕ) : ℝ) < ((n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ #(bertrandPrimes n)) : ℕ) : ℝ) := by exact_mod_cast h3
  have hpos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  have h5 := Real.log_lt_log hpos h4
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  push_cast at h5
  rw [Real.log_mul hn.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at h5
  have hsq : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ Real.sqrt (2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n); push_cast at this; exact this
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hsq hlog2n]

/-- `Real.log x + √(2x) log(2x) = o(x)`. -/
theorem isLittleO_error :
    (fun x : ℝ => Real.log x + Real.sqrt (2 * x) * Real.log (2 * x)) =o[atTop] id := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] id := Real.isLittleO_log_id_atTop
  have hT : Tendsto (fun x : ℝ => 2 * x) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have h2 : (fun x : ℝ => Real.log (2 * x)) =o[atTop] (fun x => (2 * x) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto hT
  have h3 : (fun x : ℝ => Real.sqrt (2 * x)) =O[atTop] (fun x => (2 * x) ^ (1 / 2 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.sqrt_eq_rpow, one_mul]
  have h4 := h3.mul_isLittleO h2
  have h5 : (fun x : ℝ => (2 * x) ^ (1 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ)) =O[atTop] id := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by positivity)]
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * x)]
    rfl
  exact h1.add (h4.trans_isBigO h5)

/-- **Chebyshev-type bound.** For all large `n`, `n ≤ 4 · #{p prime : n < p ≤ 2n} · Real.log (2n)`. -/
theorem eventually_bertrandPrimes_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ 4 * #(bertrandPrimes n) * Real.log (2 * n) := by
  have hb := (isLittleO_error.bound (show (0 : ℝ) < 1 / 5 by norm_num))
  have hb' := tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hb', eventually_ge_atTop 4] with n hn h4
  have hl := log_form n h4
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast h4
  simp only [id, Real.norm_eq_abs] at hn
  have hl1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2 * n : ℝ) := Real.log_nonneg (by linarith)
  have hl3 : 0 ≤ Real.sqrt (2 * n) * Real.log (2 * n) := mul_nonneg (Real.sqrt_nonneg _) hl2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (m := 2 * n) (n := 3) (α := ℝ); push_cast at this; exact this
  have hsq : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ Real.sqrt (2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n); push_cast at this; exact this
  have hsq' := mul_le_mul_of_nonneg_right hsq hl2
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; linarith
  have hlog4' : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  nlinarith [mul_le_mul_of_nonneg_right hdiv (show (0 : ℝ) ≤ Real.log 4 by linarith)]

end Erdos295UnitFractionLength
