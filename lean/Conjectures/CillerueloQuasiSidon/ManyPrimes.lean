import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Many primes in the intervals `(N, 4N]`

The written proof (joins.md and positions.md) takes families of primes in intervals `[N, 2N]`, whose
sizes tend to infinity, from the prime number theorem. The pinned Mathlib has no prime number
theorem, but it has Chebyshev's bounds `θ(x) ≤ x log 4` (`Chebyshev.theta_le_log4_mul_x`) and
`θ(n) ≥ n log 2 - log(n+1) - 2 √n log n` (`Chebyshev.theta_ge`). They give many primes in `(N, 4N]`:

* `many_primes`: for every `k` there is `N₀` such that for all `N ≥ N₀` the interval `(N, 4N]`
  contains at least `k` primes.
* `primes_mul_log_ge`: for `N ≥ 10^8` the interval `(N, 4N]` contains at least `N / log (4N)`
  primes. Both follow from `card_primes_mul_log_ge`.

Using `(N, 4N]` instead of `[N, 2N]` changes only absolute constants in positions.md and joins.md.
-/

open Real Finset

namespace CillerueloQuasiSidon

lemma log_le_four_mul_sqrt_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * √(√y) := by
  set s := √(√y)
  have hs : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hy)
  have hs4 : s ^ 4 = y := by
    have h1 : s ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (√y) ^ 2 = y := Real.sq_sqrt hy.le
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = y := by rw [h1, h2]
  rw [← hs4, Real.log_pow]
  have := Real.log_le_sub_one_of_pos hs
  push_cast
  linarith

/-- The difference `θ(M) - θ(N)` is at most the number of primes in `(N, M]` times `log M`. -/
lemma theta_sub_le (N M : ℕ) (hNM : N ≤ M) :
    Chebyshev.theta M - Chebyshev.theta N ≤
      ((Ioc N M).filter Nat.Prime).card * Real.log M := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE N ⊆ Nat.primesLE M := by
    intro p hp
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hdiff : Nat.primesLE M \ Nat.primesLE N = (Ioc N M).filter Nat.Prime := by
    ext p
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by by_contra h; exact h3 ⟨by omega, h2⟩, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
  rw [← Finset.sum_sdiff hsub, hdiff, add_sub_cancel_right]
  calc ∑ p ∈ (Ioc N M).filter Nat.Prime, Real.log p ≤
      ∑ _p ∈ (Ioc N M).filter Nat.Prime, Real.log M := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
        have h1 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        exact Real.log_le_log h1 (by exact_mod_cast (Finset.mem_Ioc.1 hpI).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The Chebyshev estimate behind `many_primes`: with `r = (4N)^{1/4}`, the number `c` of primes in
`(N, 4N]` satisfies `c log (4N) ≥ 0.34 r^4 - 8 r^3 - 4 r - 1`. -/
lemma card_primes_mul_log_ge (N : ℕ) (hN : 1 ≤ N) :
    0.34 * (√(√((4 * N : ℕ) : ℝ))) ^ 4 - 8 * (√(√((4 * N : ℕ) : ℝ))) ^ 3 -
      4 * √(√((4 * N : ℕ) : ℝ)) - 1 ≤
      ((Ioc N (4 * N)).filter Nat.Prime).card * Real.log ((4 * N : ℕ) : ℝ) := by
  set c := ((Ioc N (4 * N)).filter Nat.Prime).card
  set M : ℝ := ((4 * N : ℕ) : ℝ)
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : M = 4 * N := by simp [M]
  have hMpos : 0 < M := by rw [hM]; linarith
  set r := √(√M)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = √M := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = M := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = M := by rw [hr2, Real.sq_sqrt hMpos.le]
  -- Chebyshev's bounds
  have hup := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg _)
  have hlow := Chebyshev.theta_ge (4 * N)
  have hcount := theta_sub_le N (4 * N) (by omega)
  have hlog2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlogM : Real.log M ≤ 4 * r := log_le_four_mul_sqrt_sqrt hMpos
  have hlogM1 : Real.log (M + 1) ≤ 1 + 4 * r := by
    have h1 : Real.log (M + 1) ≤ Real.log (2 * M) :=
      Real.log_le_log (by linarith) (by rw [hM]; linarith)
    rw [Real.log_mul (by norm_num) hMpos.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  push_cast at hlow hcount
  rw [← hM] at hlow hcount
  rw [← hr2] at hlow
  have hN4 : (N : ℝ) = r ^ 4 / 4 := by rw [hr4, hM]; ring
  rw [hN4] at hup hcount
  have hrl : r ^ 2 * Real.log M ≤ r ^ 2 * (4 * r) :=
    mul_le_mul_of_nonneg_left hlogM (by positivity)
  have e1 : M * Real.log 2 = r ^ 4 * Real.log 2 := by rw [hr4]
  have e2 : r ^ 4 * 0.6931471803 ≤ r ^ 4 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have e3 : Real.log 4 * (r ^ 4 / 4) = r ^ 4 * Real.log 2 / 2 := by rw [hlog4]; ring
  have : r ^ 3 = r * r ^ 2 := by ring
  nlinarith

/-- **Many primes in `(N, 4N]`.** For every `k` there is `N₀` such that for every `N ≥ N₀` the
interval `(N, 4N]` contains at least `k` primes. -/
theorem many_primes (k : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, k ≤ ((Ioc N (4 * N)).filter Nat.Prime).card := by
  refine ⟨(100 + 12 * k) ^ 4, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by omega)) hN
  have key := card_primes_mul_log_ge N hN1
  set c := ((Ioc N (4 * N)).filter Nat.Prime).card
  set M : ℝ := ((4 * N : ℕ) : ℝ)
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hM : M = 4 * N := by simp [M]
  have hMpos : 0 < M := by rw [hM]; linarith
  set r := √(√M)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = √M := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = M := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = M := by rw [hr2, Real.sq_sqrt hMpos.le]
  -- `r` is large
  have hrbig : (100 + 12 * k : ℝ) ≤ r := by
    have h1 : ((100 + 12 * k : ℕ) : ℝ) ^ 4 ≤ M := by
      rw [hM]
      have : (((100 + 12 * k) ^ 4 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      push_cast at this ⊢
      linarith
    by_contra hlt
    push Not at hlt
    have : r ^ 4 < ((100 + 12 * k : ℕ) : ℝ) ^ 4 := by
      push_cast
      exact pow_lt_pow_left₀ hlt hr0 (by norm_num)
    linarith
  have hlogM : Real.log M ≤ 4 * r := log_le_four_mul_sqrt_sqrt hMpos
  have hk : (k : ℝ) * (4 * r) ≤ 0.34 * r ^ 4 - 8 * r ^ 3 - 4 * r - 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ r ^ 3 := by positivity
    have h1 : 0.34 * r - 8 ≥ 26 + 4 * k := by nlinarith
    have h2 : r ^ 3 * (0.34 * r - 8) ≥ r ^ 3 * (26 + 4 * k) := mul_le_mul_of_nonneg_left h1 h3
    have h4 : r ^ 3 ≥ r * 10000 := by nlinarith
    nlinarith
  have : (k : ℝ) * (4 * r) ≤ c * (4 * r) := by
    have := mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    linarith
  have hr : 0 < 4 * r := by linarith
  exact_mod_cast le_of_mul_le_mul_right this hr

/-- **A quantitative count of primes in `(N, 4N]`.** For `N ≥ 10^8` the number `c` of primes in
`(N, 4N]` satisfies `N ≤ c log (4N)`. -/
theorem primes_mul_log_ge (N : ℕ) (hN : 10 ^ 8 ≤ N) :
    (N : ℝ) ≤ ((Ioc N (4 * N)).filter Nat.Prime).card * Real.log ((4 * N : ℕ) : ℝ) := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have key := card_primes_mul_log_ge N hN1
  set M : ℝ := ((4 * N : ℕ) : ℝ)
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hM : M = 4 * N := by simp [M]
  have hMpos : 0 < M := by rw [hM]; linarith
  set r := √(√M)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = √M := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = M := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = M := by rw [hr2, Real.sq_sqrt hMpos.le]
  have hrbig : (100 : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have : r ^ 4 < (100 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hr0 (by norm_num)
    have : ((10 ^ 8 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this
    linarith
  have hN4 : (N : ℝ) = r ^ 4 / 4 := by rw [hr4, hM]; ring
  rw [hN4]
  have h3 : (0 : ℝ) ≤ r ^ 3 := by positivity
  have h1 : r ^ 3 * (0.09 * r - 8) ≥ r ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) h3
  have h4 : r ^ 3 ≥ r * 10000 := by nlinarith
  nlinarith

end CillerueloQuasiSidon
