import Conjectures.ErdosConsecutiveReciprocalGrowth
import Conjectures.Erdos1188CoveringSystems.Mertens
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Integers with a divisor in `(y, 8 y]`, and the reciprocal growth theorem without hypotheses

The module `Conjectures.ErdosConsecutiveReciprocalGrowth` proves the theorem of
`results/erdos-consecutive-reciprocal-growth/reciprocal-growth.md` from one hypothesis,
`FordHypothesis`, which bounds the number of integers with a divisor in `(y, 8 y]`. This module
proves that hypothesis and restates both theorems of the other module without it.

Main results, with `δ = 1 - (1 + log log 2) / log 2` (`divisorExponent`):

* `exists_fordBound`: there is a constant `C` such that for all natural numbers `y ≥ 2` and
  `Z ≥ y ^ 2` at most `C Z / (log y) ^ δ` integers `m ∈ [1, Z]` have a divisor `r` with
  `y < r ≤ 8 y`. This is display (1) of the written proof, for natural `y` and `Z`.
* `fordHypothesis`: `FordHypothesis` holds. It asks for the same bound with some positive
  exponent and some lower limit for `y`, and `δ > 0` by `divisorExponent_pos`.
* `erdos_consecutive_reciprocal_growth`, `erdos_consecutive_reciprocal_growth_unbounded`: the
  two theorems of the other module, with no hypothesis.

## Method

The written proof takes display (1) from Corollary 2 of Ford's paper *The distribution of
integers with a divisor in a given interval*, whose bound has a further factor of order
`(log log y) ^ (-3/2)`. That theorem is not used here. The proof below is elementary and does
not give the further factor. The exponent `δ` is the one that Erdős found in 1960 for the
density of the integers with a divisor in `(y, 2 y]` (see the introduction of Ford's paper).

Let `Ω_y(m)` be the number of prime factors of `m` that are at most `y`, counted with
multiplicity (`omegaLE y m`).

1. For fixed `1 ≤ v < 2` the sum of `v ^ Ω_y(m)` over `m ≤ Z` is `O(Z (log y) ^ (v - 1))`,
   uniformly for `y ≥ 2` and all `Z` (`sum_pow_omegaLE_le`). The primes `p ≤ y` are added one at
   a time, and each multiplies the bound by `1 + (v - 1) / (p - v)`.
2. For fixed `0 < u ≤ 1` the sum of `u ^ Ω_y(m)` over `m ≤ S` is `O(S (log y) ^ (u - 1))`,
   uniformly for `2 ≤ y ≤ S` (`sum_pow_omegaLE_le_of_le_one`). The proof combines the identity
   `log n = ∑_{d ∣ n} Λ(d)`, Chebyshev's upper bound for `ψ` and an Euler product.
3. The integers `m ≤ Z` with `Ω_y(m) ≥ log log y / log 2` are counted by step 1 with
   `v = 1 / log 2`. The other integers `m ≤ Z` with a divisor `r ∈ (y, 8 y]` are written as
   `m = r s` and counted by step 2 with `u = 1 / (2 log 2)`, applied once to `s` and once to `r`.
   Both counts are `O(Z / (log y) ^ δ)`, uniformly for `y ≥ 2` and `Z ≥ y ^ 2`.

The sums over primes use `tail_bound` and `sum_inv_sq_le'`, and step 3 uses `markov_card`. These
three lemmas are imported from the submodules `Mertens` and `Count` of
`Conjectures.Erdos1188CoveringSystems`.
-/

namespace ErdosReciprocalGrowthDivisorBound

open Finset ErdosConsecutiveReciprocalGrowth

/-! ### Counting prime factors in a set -/

/-- The number of prime factors of `m` that lie in `S`, counted with multiplicity. -/
def omegaIn (S : Finset ℕ) (m : ℕ) : ℕ := ∑ p ∈ S, m.factorization p

/-- The number `Ω_y(m)` of prime factors of `m` that are at most `y`, counted with
multiplicity. -/
def omegaLE (y m : ℕ) : ℕ := omegaIn (Nat.primesLE y) m

lemma omegaIn_one (S : Finset ℕ) : omegaIn S 1 = 0 := by simp [omegaIn]

lemma omegaIn_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaIn S (a * b) = omegaIn S a + omegaIn S b := by
  simp [omegaIn, Nat.factorization_mul ha hb, sum_add_distrib]

lemma omegaIn_prime (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    omegaIn S p = if p ∈ S then 1 else 0 := by
  simp [omegaIn, hp.factorization, Finsupp.single_apply]

/-- A sum over the multiples of `d` in `[1, Z]` is a sum over the products `d * k` with
`1 ≤ k ≤ Z / d`. -/
lemma sum_multiples (g : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (Z : ℕ) :
    ∑ m ∈ Icc 1 Z with d ∣ m, g m = ∑ k ∈ Icc 1 (Z / d), g (d * k) := by
  symm
  refine sum_nbij' (fun k => d * k) (fun m => m / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc, Nat.le_div_iff_mul_le hd] at hk
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hd hk.1, by linarith [hk.2, mul_comm k d]⟩,
      Dvd.intro _ rfl⟩
  · intro m hm
    obtain ⟨hm, k, rfl⟩ := mem_filter.1 hm
    rw [mem_Icc] at hm
    rw [Nat.mul_div_cancel_left _ hd, mem_Icc, Nat.le_div_iff_mul_le hd]
    exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hm), by linarith [hm.2, mul_comm k d]⟩
  · intro k _
    exact Nat.mul_div_cancel_left _ hd
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.1 hm).2
  · intro k _
    rfl

/-! ### Sums over primes -/

/-- Mertens' upper bound: for some constant `K`, `∑_{p ≤ y} 1/p ≤ log log y + K` for all
`y ≥ 2`. -/
lemma exists_sum_inv_primesLE_le :
    ∃ K : ℝ, ∀ y : ℕ, 2 ≤ y →
      ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p ≤ Real.log (Real.log y) + K := by
  refine ⟨1 / 2 - Real.log (Real.log 2) + (Real.log 4 + 3) / Real.log 2, fun y hy => ?_⟩
  have hsplit : Nat.primesLE y = insert 2 ((Ioc 2 y).filter Nat.Prime) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpy, hp⟩
      rcases hp.two_le.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨⟨h, hpy⟩, hp⟩
    · rintro (rfl | ⟨⟨-, hpy⟩, hp⟩)
      · exact ⟨hy, Nat.prime_two⟩
      · exact ⟨hpy, hp⟩
  have h := Erdos1188CoveringSystems.tail_bound 2 y le_rfl hy
  rw [hsplit, sum_insert (by simp)]
  push_cast at h ⊢
  linarith

/-- `∑_{p ≤ y} 1/p² ≤ 1`. -/
lemma sum_inv_sq_primesLE_le (y : ℕ) : ∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  rw [Nat.primesLE_eq_filter_Ioc_one]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  simpa using Erdos1188CoveringSystems.sum_inv_sq_le' 1 y le_rfl

/-! ### Step 1: weights `v ^ Ω_y(m)` with `1 ≤ v < 2` -/

/-- One prime at a time. Let `p` be a prime, `1 ≤ v < p` and `P ≥ 0`. Let `g (p * m) = g m` for
all `m ≠ 0`, and let the sum of `g` over `[1, Z]` be at most `P Z` for every `Z`. Then the sum of
`v ^ v_p(m) * g m` over `[1, Z]` is at most `P (1 + (v - 1) / (p - v)) Z` for every `Z`. -/
lemma sum_pow_factorization_mul_le {v : ℝ} (hv : 1 ≤ v) {p : ℕ} (hp : p.Prime) (hvp : v < p)
    {g : ℕ → ℝ} (hg : ∀ m, m ≠ 0 → g (p * m) = g m) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ Z : ℕ, ∑ m ∈ Icc 1 Z, g m ≤ P * Z) (Z : ℕ) :
    ∑ m ∈ Icc 1 Z, v ^ m.factorization p * g m ≤ P * (1 + (v - 1) / (p - v)) * Z := by
  have hpv : 0 < (p : ℝ) - v := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℝ := (v - 1) / (p - v)
  have he0 : 0 ≤ e := div_nonneg (by linarith) hpv.le
  have hep : e * (p - v) = v - 1 := div_mul_cancel₀ _ hpv.ne'
  -- the excess over `∑ g`, by strong induction from `Z / p` to `Z`
  have key : ∀ Z : ℕ, ∑ m ∈ Icc 1 Z, (v ^ m.factorization p - 1) * g m ≤ P * e * Z := by
    intro Z
    induction Z using Nat.strong_induction_on with
    | _ Z ih =>
      rcases Nat.eq_zero_or_pos Z with rfl | hZ
      · simp
      have h1 : ∑ m ∈ Icc 1 Z, (v ^ m.factorization p - 1) * g m =
          ∑ m ∈ Icc 1 Z with p ∣ m, (v ^ m.factorization p - 1) * g m := by
        refine (sum_subset (filter_subset _ _) fun m hm hm' => ?_).symm
        have : ¬ p ∣ m := fun h => hm' (mem_filter.2 ⟨hm, h⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd this]
      have h2 : ∀ k ∈ Icc 1 (Z / p), (v ^ (p * k).factorization p - 1) * g (p * k) =
          v * ((v ^ k.factorization p - 1) * g k) + (v - 1) * g k := by
        intro k hk
        have hk0 : k ≠ 0 := by have := (mem_Icc.1 hk).1; omega
        rw [hg k hk0, Nat.factorization_mul hp.ne_zero hk0, Finsupp.add_apply,
          hp.factorization_self, pow_add]
        ring
      rw [h1, sum_multiples _ hp.pos, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← mul_sum]
      have h3 := ih (Z / p) (Nat.div_lt_self hZ hp.one_lt)
      have h4 := hP (Z / p)
      have h5 : ((Z / p : ℕ) : ℝ) ≤ Z / p := Nat.cast_div_le
      calc v * ∑ k ∈ Icc 1 (Z / p), (v ^ k.factorization p - 1) * g k +
            (v - 1) * ∑ k ∈ Icc 1 (Z / p), g k
          ≤ v * (P * e * (Z / p : ℕ)) + (v - 1) * (P * (Z / p : ℕ)) := by gcongr
        _ = P * (v * e + (v - 1)) * (Z / p : ℕ) := by ring
        _ = P * (e * p) * (Z / p : ℕ) := by rw [← hep]; ring
        _ ≤ P * (e * p) * (Z / p) := by gcongr
        _ = P * e * Z := by field_simp
  calc ∑ m ∈ Icc 1 Z, v ^ m.factorization p * g m
      = ∑ m ∈ Icc 1 Z, (v ^ m.factorization p - 1) * g m + ∑ m ∈ Icc 1 Z, g m := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
    _ ≤ P * e * Z + P * Z := add_le_add (key Z) (hP Z)
    _ = P * (1 + e) * Z := by ring

/-- For `1 ≤ v < 2`, a finite set `S` of primes and every `Z`, the sum of `v ^ omegaIn S m` over
`m ∈ [1, Z]` is at most `Z ∏_{p ∈ S} (1 + (v - 1) / (p - v))`. -/
theorem sum_pow_omegaIn_le_prod {v : ℝ} (hv : 1 ≤ v) (hv2 : v < 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∀ Z : ℕ, ∑ m ∈ Icc 1 Z, v ^ omegaIn S m ≤ (∏ p ∈ S, (1 + (v - 1) / (p - v))) * Z := by
  induction S using Finset.induction_on with
  | empty => intro Z; simp [omegaIn]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hlt : ∀ q : ℕ, q.Prime → v < q := fun q hq =>
      hv2.trans_le (by exact_mod_cast hq.two_le)
    intro Z
    have h := sum_pow_factorization_mul_le hv hp (hlt p hp) (g := fun m => v ^ omegaIn S m)
      (fun m hm => by simp [omegaIn_mul S hp.ne_zero hm, omegaIn_prime S hp, hpS])
      (prod_nonneg fun q hq => by
        have := hlt q (hS' q hq)
        have : 0 ≤ (v - 1) / ((q : ℝ) - v) := div_nonneg (by linarith) (by linarith)
        linarith)
      (ih hS') Z
    rw [prod_insert hpS, mul_comm (1 + _)]
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) h
    rw [omegaIn, sum_insert hpS, pow_add, omegaIn]

/-- **Step 1.** For fixed `1 ≤ v < 2` there is a constant `C` such that for all `y ≥ 2` and all
`Z` the sum of `v ^ Ω_y(m)` over `m ∈ [1, Z]` is at most `C Z (log y) ^ (v - 1)`. -/
theorem sum_pow_omegaLE_le {v : ℝ} (hv : 1 ≤ v) (hv2 : v < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y Z : ℕ, 2 ≤ y →
      ∑ m ∈ Icc 1 Z, v ^ omegaLE y m ≤ C * Z * Real.log y ^ (v - 1) := by
  obtain ⟨K, hK⟩ := exists_sum_inv_primesLE_le
  set c : ℝ := (v - 1) * v / (1 - v / 2) with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨Real.exp ((v - 1) * K + c), Real.exp_pos _, fun y Z hy => ?_⟩
  have hlog : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have hterm : ∀ p ∈ Nat.primesLE y,
      1 + (v - 1) / ((p : ℝ) - v) ≤ Real.exp ((v - 1) * (1 / p) + c * (1 / (p : ℝ) ^ 2)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hpv : 0 < (p : ℝ) - v := by linarith
    have h1v : 0 < 1 - v / 2 := by linarith
    have hle : (v - 1) / ((p : ℝ) - v) ≤ (v - 1) * (1 / p) + c * (1 / (p : ℝ) ^ 2) := by
      have e1 : (v - 1) / ((p : ℝ) - v) =
          (v - 1) * (1 / p) + (v - 1) * v / (p * (p - v)) := by
        field_simp; ring
      have e2 : c * (1 / (p : ℝ) ^ 2) = (v - 1) * v / (p * (p * (1 - v / 2))) := by
        rw [hc]; field_simp
      rw [e1, e2]
      have : (v - 1) * v / (p * (p - v)) ≤ (v - 1) * v / (p * (p * (1 - v / 2))) := by
        apply div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity)
        apply mul_le_mul_of_nonneg_left _ hp0.le
        nlinarith
      linarith
    calc 1 + (v - 1) / ((p : ℝ) - v) ≤ Real.exp ((v - 1) / ((p : ℝ) - v)) := by
          rw [add_comm]; exact Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.2 hle
  have hprod : ∏ p ∈ Nat.primesLE y, (1 + (v - 1) / ((p : ℝ) - v)) ≤
      Real.exp ((v - 1) * K + c) * Real.log y ^ (v - 1) := by
    calc ∏ p ∈ Nat.primesLE y, (1 + (v - 1) / ((p : ℝ) - v))
        ≤ ∏ p ∈ Nat.primesLE y, Real.exp ((v - 1) * (1 / p) + c * (1 / (p : ℝ) ^ 2)) := by
          refine prod_le_prod₀ (fun p hp => ?_) hterm
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
          have : 0 ≤ (v - 1) / ((p : ℝ) - v) := div_nonneg (by linarith) (by linarith)
          linarith
      _ = Real.exp ((v - 1) * ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p +
            c * ∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [← Real.exp_sum, sum_add_distrib, mul_sum, mul_sum]
      _ ≤ Real.exp (((v - 1) * K + c) + Real.log (Real.log y) * (v - 1)) := by
          refine Real.exp_le_exp.2 ?_
          have h1 := mul_le_mul_of_nonneg_left (hK y hy) (by linarith : 0 ≤ v - 1)
          have h2 := mul_le_mul_of_nonneg_left (sum_inv_sq_primesLE_le y) hc0
          linarith
      _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hlog]
  calc ∑ m ∈ Icc 1 Z, v ^ omegaLE y m
      ≤ (∏ p ∈ Nat.primesLE y, (1 + (v - 1) / ((p : ℝ) - v))) * Z :=
        sum_pow_omegaIn_le_prod hv hv2 _ (fun p hp => Nat.prime_of_mem_primesLE hp) Z
    _ ≤ Real.exp ((v - 1) * K + c) * Real.log y ^ (v - 1) * Z := by gcongr
    _ = _ := by ring

/-! ### Step 2: weights `u ^ Ω_y(m)` with `0 < u ≤ 1` -/

/-- A mean value inequality. If `f ≥ 0` and `f n ≤ f d` whenever `d ∣ n` and `n ≠ 0`, then
`(∑_{n ≤ S} f n) log S ≤ (log 4 + 5) S ∑_{k ≤ S} f k / k`. -/
theorem sum_mul_log_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ d n, n ≠ 0 → d ∣ n → f n ≤ f d) (S : ℕ) :
    (∑ n ∈ Icc 1 S, f n) * Real.log S ≤ (Real.log 4 + 5) * S * ∑ k ∈ Icc 1 S, f k / k := by
  have hIcc : Icc 1 S = Ioc 0 S := rfl
  -- `log n = ∑_{d ∣ n} Λ(d)` and `ψ(x) ≤ (log 4 + 4) x`
  have h1 : ∑ n ∈ Icc 1 S, f n * Real.log n ≤
      (Real.log 4 + 4) * S * ∑ k ∈ Icc 1 S, f k / k := by
    let F : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
    have hF : ∀ n, n ≠ 0 → F n = f n := fun n hn => by simp [F, hn]
    calc ∑ n ∈ Icc 1 S, f n * Real.log n
        ≤ ∑ n ∈ Ioc 0 S, (F * ArithmeticFunction.vonMangoldt) n := by
          rw [hIcc]
          refine sum_le_sum fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
          rw [ArithmeticFunction.mul_apply,
            Nat.sum_divisorsAntidiagonal' (fun a b => F a * ArithmeticFunction.vonMangoldt b),
            ← ArithmeticFunction.vonMangoldt_sum, mul_sum]
          refine sum_le_sum fun d hd => ?_
          have hdn := Nat.dvd_of_mem_divisors hd
          have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn)
            (Nat.pos_of_mem_divisors hd)).ne'
          rw [hF _ hq0]
          exact mul_le_mul_of_nonneg_right (hf _ _ hn0 (Nat.div_dvd_of_dvd hdn))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ k ∈ Ioc 0 S, F k * ∑ m ∈ Ioc 0 (S / k), ArithmeticFunction.vonMangoldt m :=
          ArithmeticFunction.sum_Ioc_mul_eq_sum_sum _ _ _
      _ ≤ ∑ k ∈ Ioc 0 S, (Real.log 4 + 4) * S * (f k / k) := by
          refine sum_le_sum fun k hk => ?_
          have hk0 : k ≠ 0 := by have := (mem_Ioc.1 hk).1; omega
          have hψ := Chebyshev.psi_le_const_mul_self (x := ((S / k : ℕ) : ℝ)) (Nat.cast_nonneg _)
          rw [Chebyshev.psi, Nat.floor_natCast] at hψ
          have hdiv : ((S / k : ℕ) : ℝ) ≤ S / k := Nat.cast_div_le
          have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          rw [hF k hk0]
          calc f k * ∑ m ∈ Ioc 0 (S / k), ArithmeticFunction.vonMangoldt m
              ≤ f k * ((Real.log 4 + 4) * (S / k)) := by
                refine mul_le_mul_of_nonneg_left (hψ.trans ?_) (hf0 k)
                gcongr
            _ = _ := by ring
      _ = _ := by rw [← mul_sum, hIcc]
  -- `log (S / n) ≤ S / n`
  have h2 : ∀ n ∈ Icc 1 S, f n * Real.log S ≤ f n * Real.log n + S * (f n / n) := by
    intro n hn
    obtain ⟨hn1, hnS⟩ := mem_Icc.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hS0 : (0 : ℝ) < S := by exact_mod_cast hn1.trans hnS
    have h3 : Real.log S - Real.log n ≤ S / n := by
      rw [← Real.log_div hS0.ne' hn0.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hS0 hn0)]
    calc f n * Real.log S = f n * Real.log n + f n * (Real.log S - Real.log n) := by ring
      _ ≤ f n * Real.log n + f n * (S / n) := by
          have := mul_le_mul_of_nonneg_left h3 (hf0 n)
          linarith
      _ = _ := by ring
  calc (∑ n ∈ Icc 1 S, f n) * Real.log S = ∑ n ∈ Icc 1 S, f n * Real.log S := sum_mul _ _ _
    _ ≤ ∑ n ∈ Icc 1 S, (f n * Real.log n + S * (f n / n)) := sum_le_sum h2
    _ = ∑ n ∈ Icc 1 S, f n * Real.log n + S * ∑ n ∈ Icc 1 S, f n / n := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ (Real.log 4 + 4) * S * ∑ k ∈ Icc 1 S, f k / k + S * ∑ n ∈ Icc 1 S, f n / n := by
        linarith
    _ = _ := by ring

/-- `n ↦ u ^ omegaIn T n / n` as a monoid homomorphism. -/
noncomputable def weightHom (T : Finset ℕ) (u : ℝ) : ℕ →* ℝ where
  toFun n := u ^ omegaIn T n / n
  map_one' := by simp [omegaIn_one]
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [omegaIn_mul T ha hb, pow_add, Nat.cast_mul, mul_div_mul_comm]

/-- The Euler product bound for `∑_{k ≤ S} u ^ omegaIn T k / k`, for `0 ≤ u ≤ 1`. -/
lemma sum_pow_omegaIn_div_le_prod (T : Finset ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (S : ℕ) :
    ∑ k ∈ Icc 1 S, u ^ omegaIn T k / k ≤
      ∏ p ∈ Nat.primesLE S, (1 - u ^ omegaIn T p / p)⁻¹ := by
  have h0 : ∀ n, 0 ≤ weightHom T u n := fun n => div_nonneg (pow_nonneg hu0 _) (Nat.cast_nonneg n)
  have h1 : ∀ {p : ℕ}, p.Prime → ‖weightHom T u p‖ < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [Real.norm_of_nonneg (h0 p)]
    exact (div_lt_one (by linarith)).2 ((pow_le_one₀ hu0 hu1).trans_lt hp1)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := weightHom T u) h1 (S + 1)).2
  have hmem : ∀ n ∈ Icc 1 S, n ∈ Nat.smoothNumbers (S + 1) := fun n hn =>
    Nat.mem_smoothNumbers_of_lt (mem_Icc.1 hn).1 (Nat.lt_succ_of_le (mem_Icc.1 hn).2)
  have h := sum_le_hasSum ((Icc 1 S).subtype (· ∈ Nat.smoothNumbers (S + 1)))
    (fun i _ => h0 i) hsum
  rwa [sum_subtype_of_mem (fun n => weightHom T u n) hmem] at h

/-- **Step 2.** For fixed `0 < u ≤ 1` there is a constant `C` such that for all `2 ≤ y ≤ S` the
sum of `u ^ Ω_y(m)` over `m ∈ [1, S]` is at most `C S (log y) ^ (u - 1)`. -/
theorem sum_pow_omegaLE_le_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y S : ℕ, 2 ≤ y → y ≤ S →
      ∑ m ∈ Icc 1 S, u ^ omegaLE y m ≤ C * S * Real.log y ^ (u - 1) := by
  obtain ⟨K, hK⟩ := exists_sum_inv_primesLE_le
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := u * K + (Real.log 4 + 3) / Real.log 2 + 2 with hB
  refine ⟨(Real.log 4 + 5) * Real.exp B, by positivity, fun y S hy hyS => ?_⟩
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlS : 0 < Real.log S := Real.log_pos (by exact_mod_cast hy.trans hyS)
  set t : ℕ → ℝ := fun p => u ^ omegaLE y p / p with ht
  have ht0 : ∀ p, 0 ≤ t p := fun p => by positivity
  have htle : ∀ p, t p ≤ 1 / p := fun p => by
    simp only [ht]; gcongr; exact pow_le_one₀ hu0.le hu1
  have hhalf : ∀ p ∈ Nat.primesLE S, t p ≤ 1 / 2 := fun p hp =>
    (htle p).trans (one_div_le_one_div_of_le two_pos
      (by exact_mod_cast Nat.two_le_of_mem_primesLE hp))
  -- one Euler factor
  have hfac : ∀ p ∈ Nat.primesLE S, (1 - t p)⁻¹ ≤ Real.exp (t p + 2 * (1 / (p : ℝ) ^ 2)) := by
    intro p hp
    have hpos : 0 < 1 - t p := by linarith [hhalf p hp]
    have hsq : t p ^ 2 ≤ 1 / (p : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (ht0 p) (htle p) 2).trans_eq (by rw [div_pow, one_pow])
    have e : (1 - t p)⁻¹ = t p / (1 - t p) + 1 := by field_simp; ring
    have h3 : t p / (1 - t p) ≤ t p + 2 * t p ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg (pow_nonneg (ht0 p) 2) (by linarith [hhalf p hp] : 0 ≤ 1 - 2 * t p)]
    rw [e]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (by linarith))
  -- the first-order terms: weight `u` for `p ≤ y`, weight `1` for `y < p ≤ S`
  have hfirst : ∑ p ∈ Nat.primesLE S, t p ≤
      u * (Real.log (Real.log y) + K) +
        (Real.log (Real.log S) - Real.log (Real.log y) + (Real.log 4 + 3) / Real.log 2) := by
    have hval : ∀ p ∈ Nat.primesLE S, t p = if p ≤ y then u * (1 / p) else 1 / p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      simp only [ht, omegaLE, omegaIn_prime _ hpp, Nat.mem_primesLE, hpp, and_true]
      split_ifs <;> simp [div_eq_mul_inv]
    have e1 : (Nat.primesLE S).filter (· ≤ y) = Nat.primesLE y := by
      ext p; simp only [mem_filter, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hyS, h.2⟩, h.1⟩⟩
    have e2 : (Nat.primesLE S).filter (fun p => ¬ p ≤ y) = (Ioc y S).filter Nat.Prime := by
      ext p; simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, not_le]; tauto
    rw [sum_congr rfl hval, sum_ite, e1, e2, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hK y hy) hu0.le
    have h2 := Erdos1188CoveringSystems.tail_bound y S hy hyS
    have h3 : (Real.log 4 + 3) / Real.log y ≤ (Real.log 4 + 3) / Real.log 2 := by
      have := Real.log_le_log two_pos hy2
      gcongr
    linarith
  -- the Euler product
  have hprod : ∑ k ∈ Icc 1 S, u ^ omegaLE y k / k ≤
      Real.exp B * Real.log y ^ (u - 1) * Real.log S := by
    calc ∑ k ∈ Icc 1 S, u ^ omegaLE y k / k
        ≤ ∏ p ∈ Nat.primesLE S, (1 - t p)⁻¹ := sum_pow_omegaIn_div_le_prod _ hu0.le hu1 S
      _ ≤ ∏ p ∈ Nat.primesLE S, Real.exp (t p + 2 * (1 / (p : ℝ) ^ 2)) :=
          prod_le_prod₀ (fun p hp => inv_nonneg.2 (by linarith [hhalf p hp])) hfac
      _ = Real.exp (∑ p ∈ Nat.primesLE S, t p +
            2 * ∑ p ∈ Nat.primesLE S, 1 / (p : ℝ) ^ 2) := by
          rw [← Real.exp_sum, sum_add_distrib, mul_sum]
      _ ≤ Real.exp (B + Real.log (Real.log y) * (u - 1) + Real.log (Real.log S)) := by
          refine Real.exp_le_exp.2 ?_
          have := sum_inv_sq_primesLE_le S
          linarith
      _ = _ := by
          rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hly, Real.exp_log hlS]
  have hmean := sum_mul_log_le (f := fun m => u ^ omegaLE y m) (fun n => by positivity)
    (by
      rintro d n hn ⟨k, rfl⟩
      have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
      have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
      simp only [omegaLE, omegaIn_mul _ hd0 hk0]
      exact pow_le_pow_of_le_one hu0.le hu1 (Nat.le_add_right _ _)) S
  refine le_of_mul_le_mul_right (hmean.trans ?_) hlS
  calc (Real.log 4 + 5) * S * ∑ k ∈ Icc 1 S, u ^ omegaLE y k / k
      ≤ (Real.log 4 + 5) * S * (Real.exp B * Real.log y ^ (u - 1) * Real.log S) := by gcongr
    _ = _ := by ring

/-! ### Step 3: integers with a divisor in `(y, 8 y]` -/

/-- The exponent `δ = 1 - (1 + log log 2) / log 2` of display (1) in the written proof. -/
noncomputable def divisorExponent : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

lemma divisorExponent_pos : 0 < divisorExponent := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.log_lt_sub_one_of_pos h2 (by linarith [Real.log_two_lt_d9] : _ < _).ne
  rw [divisorExponent, sub_pos, div_lt_one h2]
  linarith

/-- For `Ω = log ℓ / log 2` the weight `w ^ Ω` is a power of `ℓ`. -/
lemma rpow_log_div_log_two {w ℓ : ℝ} (hw : 0 < w) (hℓ : 0 < ℓ) :
    w ^ (Real.log ℓ / Real.log 2) = ℓ ^ (Real.log w / Real.log 2) := by
  rw [Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hℓ]
  ring_nf

/-- Dividing a bound by the power `ℓ ^ a`. -/
lemma le_div_rpow_of_mul_le {ℓ : ℝ} (hℓ : 0 < ℓ) {n X a δ : ℝ}
    (h : n * ℓ ^ a ≤ X * ℓ ^ (a - δ)) : n ≤ X / ℓ ^ δ := by
  refine le_of_mul_le_mul_right (h.trans_eq ?_) (Real.rpow_pos_of_pos hℓ a)
  rw [Real.rpow_sub hℓ]
  ring

/-- **Step 3, first case.** There is a constant `C` such that for all `y ≥ 2` and all `Z` at most
`C Z / (log y) ^ δ` integers `m ∈ [1, Z]` have `Ω_y(m) ≥ log log y / log 2`. -/
theorem card_many_prime_factors_le :
    ∃ C : ℝ, ∀ y Z : ℕ, 2 ≤ y →
      (#{m ∈ Icc 1 Z | Real.log (Real.log y) / Real.log 2 ≤ (omegaLE y m : ℝ)} : ℝ) ≤
        C * Z / Real.log y ^ divisorExponent := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set v : ℝ := (Real.log 2)⁻¹ with hv
  have hv0 : 0 < v := inv_pos.2 h2
  have hv1 : 1 ≤ v := (one_le_inv₀ h2).2 (by linarith [Real.log_two_lt_d9])
  have hv2 : v < 2 := (inv_lt_comm₀ h2 two_pos).2 (by linarith [Real.log_two_gt_d9])
  obtain ⟨C, -, h⟩ := sum_pow_omegaLE_le hv1 hv2
  refine ⟨C, fun y Z hy => ?_⟩
  have hℓ : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  set ℓ : ℝ := Real.log y
  set T : ℝ := Real.log ℓ / Real.log 2 with hT
  have hexp : Real.log v / Real.log 2 - divisorExponent = v - 1 := by
    rw [hv, Real.log_inv, divisorExponent]
    ring
  refine le_div_rpow_of_mul_le hℓ (a := Real.log v / Real.log 2) ?_
  rw [hexp, ← rpow_log_div_log_two hv0 hℓ, ← hT]
  have hsub : {m ∈ Icc 1 Z | T ≤ (omegaLE y m : ℝ)} ⊆ {m ∈ Icc 1 Z | v ^ T ≤ v ^ omegaLE y m} :=
    monotone_filter_right _ fun m _ hm => by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hv1 hm
  calc (#{m ∈ Icc 1 Z | T ≤ (omegaLE y m : ℝ)} : ℝ) * v ^ T
      ≤ #{m ∈ Icc 1 Z | v ^ T ≤ v ^ omegaLE y m} * v ^ T := by gcongr
    _ ≤ ∑ m ∈ Icc 1 Z, v ^ omegaLE y m :=
        Erdos1188CoveringSystems.markov_card _ _ (fun _ _ => by positivity) _
    _ ≤ C * Z * ℓ ^ (v - 1) := h y Z hy

/-- For `f ≥ 0`, the sum of `f m` over the integers `m ∈ [1, Z]` with a divisor `r ∈ (y, 8 y]` is
at most the sum of `f (r * s)` over all integers `r ∈ (y, 8 y]` and `s ∈ [1, Z / r]`. -/
lemma sum_hasDivIn_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (y Z : ℕ) :
    ∑ m ∈ Icc 1 Z with HasDivIn y m, f m ≤
      ∑ r ∈ Ioc y (8 * y), ∑ s ∈ Icc 1 (Z / r), f (r * s) := by
  calc ∑ m ∈ Icc 1 Z with HasDivIn y m, f m
      ≤ ∑ m ∈ Icc 1 Z with HasDivIn y m, ∑ r ∈ Ioc y (8 * y), if r ∣ m then f m else 0 := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨r, hr, hrm⟩ := (mem_filter.1 hm).2
        calc f m = if r ∣ m then f m else 0 := by simp [hrm]
          _ ≤ _ := single_le_sum (f := fun r => if r ∣ m then f m else 0)
              (fun r _ => ite_nonneg (hf m) le_rfl) hr
    _ ≤ ∑ m ∈ Icc 1 Z, ∑ r ∈ Ioc y (8 * y), if r ∣ m then f m else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
          sum_nonneg fun r _ => ite_nonneg (hf m) le_rfl
    _ = ∑ r ∈ Ioc y (8 * y), ∑ s ∈ Icc 1 (Z / r), f (r * s) := by
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        rw [← sum_filter, sum_multiples f (by have := (mem_Ioc.1 hr).1; omega)]

/-- **Step 3, second case.** There is a constant `C` such that for all `y ≥ 2` and `Z ≥ y ^ 2` at
most `C Z / (log y) ^ δ` integers `m ∈ [1, Z]` with `Ω_y(m) ≤ log log y / log 2` have a divisor
`r` with `y < r ≤ 8 y`. -/
theorem card_hasDivIn_few_prime_factors_le :
    ∃ C : ℝ, ∀ y Z : ℕ, 2 ≤ y → y ^ 2 ≤ Z →
      (#{m ∈ Icc 1 Z | HasDivIn y m ∧
          (omegaLE y m : ℝ) ≤ Real.log (Real.log y) / Real.log 2} : ℝ) ≤
        C * Z / Real.log y ^ divisorExponent := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u : ℝ := (2 * Real.log 2)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 (by positivity)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.log_two_gt_d9])
  obtain ⟨C, hC, h⟩ := sum_pow_omegaLE_le_of_le_one hu0 hu1
  refine ⟨128 * C ^ 2, fun y Z hy hyZ => ?_⟩
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hℓ : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  set ℓ : ℝ := Real.log y
  set T : ℝ := Real.log ℓ / Real.log 2 with hT
  set f : ℕ → ℝ := fun m => u ^ omegaLE y m with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => by positivity
  have hexp : Real.log u / Real.log 2 - divisorExponent = (u - 1) + (u - 1) := by
    rw [hu, Real.log_inv, Real.log_mul two_ne_zero h2.ne', divisorExponent]
    field_simp
    ring
  -- the sum over the cofactor `s` of a fixed `r`, by step 2 on `[1, 16 (Z / r)]`
  have hinner : ∀ r ∈ Ioc y (8 * y),
      ∑ s ∈ Icc 1 (Z / r), f (r * s) ≤ f r * (16 * C * (Z / y) * ℓ ^ (u - 1)) := by
    intro r hr
    obtain ⟨hyr, hr8⟩ := mem_Ioc.1 hr
    have hr0 : 0 < r := by omega
    rcases Nat.eq_zero_or_pos (Z / r) with hS0 | hS1
    · rw [hS0]
      simpa using mul_nonneg (hf0 r) (by positivity)
    have hmul : ∀ s ∈ Icc 1 (Z / r), f (r * s) = f r * f s := by
      intro s hs
      have hs0 : s ≠ 0 := by have := (mem_Icc.1 hs).1; omega
      simp only [hf, omegaLE, omegaIn_mul _ hr0.ne' hs0, pow_add]
    have hlow : y ≤ 16 * (Z / r) := by
      have : y / 8 ≤ Z / r := by
        rw [Nat.le_div_iff_mul_le hr0]
        calc y / 8 * r ≤ y / 8 * (8 * y) := Nat.mul_le_mul_left _ hr8
          _ = y / 8 * 8 * y := by ring
          _ ≤ y * y := Nat.mul_le_mul_right _ (Nat.div_mul_le_self y 8)
          _ = y ^ 2 := by ring
          _ ≤ Z := hyZ
      omega
    have hS : ((Z / r : ℕ) : ℝ) ≤ Z / y := by
      refine Nat.cast_div_le.trans ?_
      have : (y : ℝ) ≤ r := by exact_mod_cast hyr.le
      gcongr
    rw [sum_congr rfl hmul, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hf0 r)
    calc ∑ s ∈ Icc 1 (Z / r), f s ≤ ∑ s ∈ Icc 1 (16 * (Z / r)), f s :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun s _ _ => hf0 s
      _ ≤ C * (16 * (Z / r) : ℕ) * ℓ ^ (u - 1) := h y _ hy hlow
      _ = 16 * C * (Z / r : ℕ) * ℓ ^ (u - 1) := by push_cast; ring
      _ ≤ 16 * C * (Z / y) * ℓ ^ (u - 1) := by gcongr
  refine le_div_rpow_of_mul_le hℓ (a := Real.log u / Real.log 2) ?_
  rw [hexp, ← rpow_log_div_log_two hu0 hℓ, ← hT]
  have hsub : {m ∈ Icc 1 Z | HasDivIn y m ∧ (omegaLE y m : ℝ) ≤ T} ⊆
      {m ∈ {m ∈ Icc 1 Z | HasDivIn y m} | u ^ T ≤ f m} := by
    intro m hm
    obtain ⟨hm, hdiv, hΩ⟩ := mem_filter.1 hm
    refine mem_filter.2 ⟨mem_filter.2 ⟨hm, hdiv⟩, ?_⟩
    simp only [hf]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hΩ
  calc (#{m ∈ Icc 1 Z | HasDivIn y m ∧ (omegaLE y m : ℝ) ≤ T} : ℝ) * u ^ T
      ≤ #{m ∈ {m ∈ Icc 1 Z | HasDivIn y m} | u ^ T ≤ f m} * u ^ T := by gcongr
    _ ≤ ∑ m ∈ Icc 1 Z with HasDivIn y m, f m :=
        Erdos1188CoveringSystems.markov_card _ _ (fun m _ => hf0 m) _
    _ ≤ ∑ r ∈ Ioc y (8 * y), ∑ s ∈ Icc 1 (Z / r), f (r * s) := sum_hasDivIn_le hf0 y Z
    _ ≤ ∑ r ∈ Ioc y (8 * y), f r * (16 * C * (Z / y) * ℓ ^ (u - 1)) := sum_le_sum hinner
    _ = (∑ r ∈ Ioc y (8 * y), f r) * (16 * C * (Z / y) * ℓ ^ (u - 1)) := (sum_mul _ _ _).symm
    _ ≤ (∑ r ∈ Icc 1 (8 * y), f r) * (16 * C * (Z / y) * ℓ ^ (u - 1)) := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun r hr => ?_)
          fun r _ _ => hf0 r) (by positivity)
        rw [mem_Ioc] at hr
        exact mem_Icc.2 ⟨by omega, hr.2⟩
    _ ≤ (C * (8 * y : ℕ) * ℓ ^ (u - 1)) * (16 * C * (Z / y) * ℓ ^ (u - 1)) := by
        gcongr
        exact h y (8 * y) hy (by omega)
    _ = 128 * C ^ 2 * Z * (ℓ ^ (u - 1) * ℓ ^ (u - 1)) := by
        push_cast
        field_simp
        ring
    _ = 128 * C ^ 2 * Z * ℓ ^ ((u - 1) + (u - 1)) := by rw [Real.rpow_add hℓ]

/-! ### The divisor estimate and the two theorems -/

/-- **Integers with a divisor in `(y, 8 y]`.** With `δ = 1 - (1 + log log 2) / log 2` there is a
constant `C` such that for all natural numbers `y ≥ 2` and `Z ≥ y ^ 2` at most
`C Z / (log y) ^ δ` integers `m ∈ [1, Z]` have a divisor `r` with `y < r ≤ 8 y`. -/
theorem exists_fordBound : ∃ C : ℝ, FordBound C divisorExponent 2 := by
  obtain ⟨C₁, h₁⟩ := card_many_prime_factors_le
  obtain ⟨C₂, h₂⟩ := card_hasDivIn_few_prime_factors_le
  refine ⟨C₁ + C₂, fun y Z hy hyZ => ?_⟩
  set T : ℝ := Real.log (Real.log y) / Real.log 2
  have hcover : (Icc 1 Z).filter (HasDivIn y) ⊆
      {m ∈ Icc 1 Z | T ≤ (omegaLE y m : ℝ)} ∪
        {m ∈ Icc 1 Z | HasDivIn y m ∧ (omegaLE y m : ℝ) ≤ T} := by
    intro m hm
    obtain ⟨hm, hdiv⟩ := mem_filter.1 hm
    rcases le_total T (omegaLE y m : ℝ) with hΩ | hΩ
    · exact mem_union_left _ (mem_filter.2 ⟨hm, hΩ⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hm, hdiv, hΩ⟩)
  have hcard : (((Icc 1 Z).filter (HasDivIn y)).card : ℝ) ≤
      #{m ∈ Icc 1 Z | T ≤ (omegaLE y m : ℝ)} +
        #{m ∈ Icc 1 Z | HasDivIn y m ∧ (omegaLE y m : ℝ) ≤ T} := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  refine (hcard.trans (add_le_add (h₁ y Z hy) (h₂ y Z hy hyZ))).trans_eq ?_
  ring

/-- The hypothesis of the two theorems in `Conjectures.ErdosConsecutiveReciprocalGrowth` holds,
with exponent `δ = 1 - (1 + log log 2) / log 2` and `y₀ = 2`. -/
theorem fordHypothesis : FordHypothesis :=
  let ⟨C, hC⟩ := exists_fordBound
  ⟨divisorExponent, divisorExponent_pos, C, 2, hC⟩

/-- **Main theorem, with no hypothesis.** There is a strictly increasing sequence `a` of positive
integers such that no term is the sum of two or more consecutive terms, and there are constants
`c₁, c₂ > 0` and `x₀` such that for every real `x ≥ x₀` the sum of `1 / m` over the terms `m < x`
lies between `c₁ (log log x) ^ 2` and `c₂ (log log x) ^ 2`. -/
theorem erdos_consecutive_reciprocal_growth :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
        c₁ * Real.log (Real.log x) ^ 2 ≤ recipSum (Set.range a) x ∧
        recipSum (Set.range a) x ≤ c₂ * Real.log (Real.log x) ^ 2 :=
  ErdosConsecutiveReciprocalGrowth.erdos_consecutive_reciprocal_growth fordHypothesis

/-- **Corollary, with no hypothesis.** There is a strictly increasing sequence `a` of positive
integers such that no term is the sum of two or more consecutive terms, and the sum of `1 / m`
over the terms `m < x`, divided by `log log x`, tends to infinity as the real number `x` does. So
the order `log log x` suggested by Erdős is exceeded by an unbounded factor. -/
theorem erdos_consecutive_reciprocal_growth_unbounded :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      Filter.Tendsto (fun x : ℝ => recipSum (Set.range a) x / Real.log (Real.log x))
        Filter.atTop Filter.atTop :=
  ErdosConsecutiveReciprocalGrowth.erdos_consecutive_reciprocal_growth_unbounded fordHypothesis

end ErdosReciprocalGrowthDivisorBound
