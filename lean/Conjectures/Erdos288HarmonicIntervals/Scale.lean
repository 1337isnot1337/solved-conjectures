import Conjectures.Erdos288HarmonicIntervals.Arith
import Conjectures.Erdos288HarmonicIntervals.PrimeCount

/-!
# Elementary estimates for the scale-separation argument

* `recipSum_le_card_div`: `∑_{j=c}^{d} 1/j ≤ (d-c+1)/c`.
* `recipSum_le_log`: `∑_{j=a}^{b} 1/j ≤ log b - log (a-1)` for `a ≥ 2` (integral comparison).
* `bertrandPrimes_mul_log_le`: for a disjoint solution with `a ≤ n+1` and `n = ⌊b/2⌋`,
  every prime of `(n, 2n]` divides an upper denominator, so
  `#primes · log (n+1) ≤ (d-c+1) · log d`.
-/

namespace Erdos288HarmonicIntervals

open Finset

theorem recipSum_nonneg (a b : ℕ) : 0 ≤ recipSum a b :=
  sum_nonneg fun j _ => by positivity

theorem recipSum_pos {c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d) : 0 < recipSum c d := by
  refine sum_pos (fun j hj => ?_) ⟨c, by simp only [mem_Icc]; omega⟩
  simp only [mem_Icc] at hj
  have : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  positivity

theorem recipSum_le_card_div {c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d) :
    (recipSum c d : ℝ) ≤ ((d - c + 1 : ℕ) : ℝ) / c := by
  rw [recipSum]
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  calc ∑ j ∈ Icc c d, (1 / (j : ℝ)) ≤ ∑ _j ∈ Icc c d, (1 / (c : ℝ)) := by
        refine sum_le_sum fun j hj => ?_
        simp only [mem_Icc] at hj
        exact one_div_le_one_div_of_le hcR (by exact_mod_cast hj.1)
    _ = ((d - c + 1 : ℕ) : ℝ) / c := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show d + 1 - c = d - c + 1 by omega]
        ring

/-- `1/y ≤ log y - log (y - 1)` for `y > 1`. -/
theorem inv_le_log_sub {y : ℝ} (hy : 1 < y) : 1 / y ≤ Real.log y - Real.log (y - 1) := by
  have hy0 : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (y - 1) / y by
    exact div_pos (by linarith) hy0)
  rw [Real.log_div (by linarith) hy0.ne'] at h
  have : (y - 1) / y - 1 = -(1 / y) := by field_simp; ring
  linarith

/-- Integral comparison: `∑_{j=a}^{b} 1/j ≤ log b - log (a-1)` for `2 ≤ a ≤ b + 1`. -/
theorem recipSum_le_log {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (recipSum a (a - 1 + n) : ℝ) ≤ Real.log ((a - 1 + n : ℕ) : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    rw [recipSum, Icc_eq_empty_of_lt (by omega)]
    simp
  | succ n ih =>
    have hIcc : Icc a (a - 1 + (n + 1)) = insert (a + n) (Icc a (a - 1 + n)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : a + n ∉ Icc a (a - 1 + n) := by simp only [mem_Icc]; omega
    rw [recipSum, hIcc, sum_insert hnot, ← recipSum]
    push_cast
    have h1 : (1 : ℝ) < ((a + n : ℕ) : ℝ) := by exact_mod_cast (show 1 < a + n by omega)
    have h2 := inv_le_log_sub h1
    have e1 : ((a + n : ℕ) : ℝ) - 1 = ((a - 1 + n : ℕ) : ℝ) := by
      rw [show a + n = (a - 1 + n) + 1 by omega]; push_cast; ring
    have e2 : ((a - 1 + (n + 1) : ℕ) : ℝ) = ((a + n : ℕ) : ℝ) := by
      congr 1; omega
    rw [e1] at h2
    push_cast at ih h2 e2 ⊢
    rw [e2]
    linarith

/-- Double counting: for a disjoint solution with `a ≤ n + 1`, where `n = ⌊b/2⌋`,
`#{p prime : n < p ≤ 2n} · log (n+1) ≤ (d-c+1) · log d`. -/
theorem bertrandPrimes_mul_log_le {a b c d : ℕ} {m : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m)
    (han : a ≤ b / 2 + 1) :
    (#(bertrandPrimes (b / 2)) : ℝ) * Real.log (b / 2 + 1 : ℕ) ≤
      ((d - c + 1 : ℕ) : ℝ) * Real.log d := by
  set n := b / 2
  set P := bertrandPrimes n
  have hdiv : ∀ p ∈ P, ∃ j ∈ Icc c d, p ∣ j := by
    intro p hp
    simp only [P, bertrandPrimes, mem_filter, mem_Ioc] at hp
    exact upper_half_prime_dvd_upper ha hab hbc hcd hm hp.2 (by omega) (by omega) (by omega)
  have hsub : P ⊆ (Icc c d).biUnion (fun j => P.filter (· ∣ j)) := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := hdiv p hp
    exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨hp, hpj⟩⟩
  have hcard : #P ≤ ∑ j ∈ Icc c d, #(P.filter (· ∣ j)) :=
    (card_le_card hsub).trans card_biUnion_le
  have hlogn : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast (by omega))
  have heach : ∀ j ∈ Icc c d, (#(P.filter (· ∣ j)) : ℝ) * Real.log (n + 1 : ℕ) ≤ Real.log d := by
    intro j hj
    simp only [mem_Icc] at hj
    have hj0 : 0 < j := by omega
    have hprod : ∏ p ∈ P.filter (· ∣ j), p ∣ j := by
      refine Finset.prod_primes_dvd j (fun p hp => ?_) (fun p hp => (mem_filter.1 hp).2)
      simp only [P, bertrandPrimes, mem_filter] at hp
      exact hp.1.2.prime
    have hle1 : (n + 1) ^ #(P.filter (· ∣ j)) ≤ ∏ p ∈ P.filter (· ∣ j), p := by
      rw [← prod_const]
      refine prod_le_prod fun p hp => ?_
      simp only [P, bertrandPrimes, mem_filter, mem_Ioc] at hp
      omega
    have hle2 : (n + 1) ^ #(P.filter (· ∣ j)) ≤ d :=
      hle1.trans ((Nat.le_of_dvd hj0 hprod).trans hj.2)
    have hR : (((n + 1) ^ #(P.filter (· ∣ j)) : ℕ) : ℝ) ≤ d := by exact_mod_cast hle2
    have hpos : (0 : ℝ) < (((n + 1) ^ #(P.filter (· ∣ j)) : ℕ) : ℝ) := by positivity
    have := Real.log_le_log hpos hR
    push_cast at this
    rw [Real.log_pow] at this
    push_cast
    linarith
  calc (#P : ℝ) * Real.log (n + 1 : ℕ)
      ≤ (∑ j ∈ Icc c d, (#(P.filter (· ∣ j)) : ℝ)) * Real.log (n + 1 : ℕ) := by
        gcongr; exact_mod_cast hcard
    _ = ∑ j ∈ Icc c d, (#(P.filter (· ∣ j)) : ℝ) * Real.log (n + 1 : ℕ) := by rw [sum_mul]
    _ ≤ ∑ _j ∈ Icc c d, Real.log d := sum_le_sum heach
    _ = ((d - c + 1 : ℕ) : ℝ) * Real.log d := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show d + 1 - c = d - c + 1 by omega]

end Erdos288HarmonicIntervals
