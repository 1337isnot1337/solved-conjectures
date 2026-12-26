import Mathlib
import Definitions.Def_Prove2MeReciprocalGrowth

set_option maxHeartbeats 4000000


namespace Erdos1188CoveringSystems

open Finset Real Nat

def smoothPart (v n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ≤ v), p ^ n.factorization p

theorem smoothPart_pos (v n : ℕ) : 0 < smoothPart v n :=
  prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _

theorem prod_primeFactors_pow (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem smoothPart_eq_self {v n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ≤ v) :
    smoothPart v n = n := by
  unfold smoothPart
  rw [filter_true_of_mem h]
  exact prod_primeFactors_pow n hn
noncomputable def Lsum (v n : ℕ) : ℝ :=
  ∑ p ∈ range (v + 1), (n.factorization p : ℝ) * Real.log p

theorem log_smoothPart_eq (v n : ℕ) : Real.log (smoothPart v n) = Lsum v n := by
  unfold smoothPart Lsum
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
      exact_mod_cast (pow_pos this.pos _).ne')]
  simp only [Nat.cast_pow, Real.log_pow]
  apply sum_subset
  · intro p hp
    rw [mem_filter] at hp
    rw [mem_range]; omega
  · intro p hp hpn
    have : n.factorization p = 0 := by
      by_contra h
      apply hpn
      rw [mem_filter]
      refine ⟨?_, by rw [mem_range] at hp; omega⟩
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.2 h
    simp [this]

theorem sum_factorization_Icc (x p : ℕ) :
    ∑ n ∈ Icc 1 x, n.factorization p = (x !).factorization p := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero x), Finsupp.add_apply]
    ring

theorem sum_Lsum (v x : ℕ) :
    ∑ n ∈ Icc 1 x, Lsum v n = ∑ p ∈ range (v + 1), ((x !).factorization p : ℝ) * Real.log p := by
  unfold Lsum
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, ← sum_factorization_Icc x p, Nat.cast_sum]

theorem log_factorial_eq (x : ℕ) :
    Real.log (x ! : ℝ) = ∑ p ∈ range (x + 1), ((x !).factorization p : ℝ) * Real.log p := by
  have h := log_smoothPart_eq x (x !)
  rw [smoothPart_eq_self (Nat.factorial_ne_zero x) (fun p hp => ?_)] at h
  · exact h
  · exact (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).1
      (Nat.dvd_of_mem_primeFactors hp)

theorem factorization_factorial_le_real {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ((x !).factorization p : ℝ) ≤ (x : ℝ) / ((p : ℝ) - 1) := by
  have h1 := Nat.factorization_factorial_le_div_pred hp x
  have h2 : ((x / (p - 1) : ℕ) : ℝ) ≤ (x : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h2
  exact (Nat.cast_le.2 h1).trans h2

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (x : ℕ) :
    x / p ≤ (x !).factorization p := by
  have h1 := Nat.factorization_factorial_mul hp (n := x / p)
  have h2 : (p * (x / p))! ∣ x ! := Nat.factorial_dvd_factorial (Nat.mul_div_le x p)
  have h3 := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).2 h2 p
  omega

theorem real_div_sub_one_le {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (x : ℝ) / p - 1 ≤ ((x / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod x p
  have hm := Nat.mod_lt x hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (x : ℝ) = p * ((x / p : ℕ) : ℝ) + ((x % p : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hmr : ((x % p : ℕ) : ℝ) < p := by exact_mod_cast hm
  rw [div_sub_one hpr.ne', div_le_iff₀ hpr, e]
  nlinarith

/-- `a p = log p / p` for primes and `0` otherwise. -/
noncomputable def aP (p : ℕ) : ℝ := if p.Prime then Real.log p / p else 0

/-- `S n = ∑_{p ≤ n} log p / p`. -/
noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ range (n + 1), aP p

theorem log_primorial_le (n : ℕ) :
    ∑ p ∈ range (n + 1), (if p.Prime then Real.log p else 0) ≤ n * Real.log 4 := by
  have h1 : Real.log (primorial n : ℝ) =
      ∑ p ∈ range (n + 1), (if p.Prime then Real.log p else 0) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (mem_filter.1 hp).2
      exact_mod_cast this.pos.ne'), sum_filter]
  rw [← h1, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast primorial_pos n)
  exact_mod_cast primorial_le_four_pow n

/-- Mertens' first theorem, upper half. -/
theorem Sm_le (n : ℕ) (hn : 1 ≤ n) : Sm n ≤ Real.log n + Real.log 4 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ range (n + 1),
      (n : ℝ) * aP p - (if p.Prime then Real.log p else 0) ≤
        ((n !).factorization p : ℝ) * Real.log p := by
    intro p _
    unfold aP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := real_div_sub_one_le hp.pos n
      have h2 : ((n / p : ℕ) : ℝ) ≤ ((n !).factorization p : ℝ) :=
        Nat.cast_le.2 (div_le_factorization_factorial hp n)
      have e : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, ← log_factorial_eq] at hsum
  have hfac : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hprim := log_primorial_le n
  have : (n : ℝ) * Sm n ≤ n * (Real.log n + Real.log 4) := by
    unfold Sm; nlinarith
  exact le_of_mul_le_mul_left this hnr

/-- The telescoping majorant `g m = (log m + 2) / m`. -/
noncomputable def gT (m : ℕ) : ℝ := (Real.log m + 2) / m

theorem gT_step (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m + 1 : ℕ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) ≤ gT m - gT (m + 1) := by
  unfold gT
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  have hpos : (0 : ℝ) < m := by linarith
  have hlog : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by positivity) hpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1) / m by positivity)
    have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have e1 : ((m : ℝ) + 1 - 1) = m := by ring
  rw [e1]
  have key : ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 2 := by
    have h1 : ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ ((m : ℝ) + 1) * (1 / m) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : ((m : ℝ) + 1) * (1 / m) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    linarith
  rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hmm : (0 : ℝ) < ((m : ℝ) + 1) * m := by positivity
  have : Real.log ((m : ℝ) + 1) ≤ (Real.log m + 2) * ((m : ℝ) + 1) - m * (Real.log ((m : ℝ) + 1) + 2) := by
    nlinarith
  calc Real.log ((m : ℝ) + 1) * (m * ((m : ℝ) + 1))
      = Real.log ((m : ℝ) + 1) * (((m : ℝ) + 1) * m) := by ring
    _ ≤ ((Real.log m + 2) * ((m : ℝ) + 1) - m * (Real.log ((m : ℝ) + 1) + 2)) * (((m : ℝ) + 1) * m) :=
        mul_le_mul_of_nonneg_right this hmm.le

/-- `b p = log p / (p (p - 1))` for primes, `0` otherwise. -/
noncomputable def bP (p : ℕ) : ℝ :=
  if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0

theorem gT_nonneg (m : ℕ) : 0 ≤ gT m := by
  unfold gT
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast h)
    positivity

theorem sum_bP_le (n : ℕ) (hn : 1 ≤ n) : ∑ p ∈ range (n + 1), bP p ≤ 2 - gT n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [sum_range_succ, bP, gT, Nat.not_prime_zero, Nat.not_prime_one]
  | succ n hn ih =>
    rw [sum_range_succ]
    have hstep : bP (n + 1) ≤ gT n - gT (n + 1) := by
      have h := gT_step n hn
      unfold bP
      split_ifs
      · exact h
      · have : 0 ≤ Real.log (n + 1 : ℕ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          apply div_nonneg (Real.log_nonneg h1)
          push_cast; nlinarith
        linarith
    linarith

/-- Mertens' first theorem, lower half. -/
theorem Sm_ge (n : ℕ) (hn : 1 ≤ n) : Real.log n - 3 ≤ Sm n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ range (n + 1),
      ((n !).factorization p : ℝ) * Real.log p ≤ (n : ℝ) * aP p + n * bP p := by
    intro p _
    unfold aP bP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := factorization_factorial_le_real hp n
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have e : (n : ℝ) * (Real.log p / p) + n * (Real.log p / (p * (p - 1))) =
          (n : ℝ) / (p - 1) * Real.log p := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 hl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← log_factorial_eq] at hsum
  have hfac : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) hnr.le n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf] at h
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp, Real.log_pow] at h2
    linarith
  have hb := sum_bP_le n hn
  have hg := gT_nonneg n
  have : (n : ℝ) * (Real.log n - 3) ≤ n * Sm n := by
    unfold Sm; nlinarith
  exact le_of_mul_le_mul_left this hnr

/-- Discrete partial summation for `∑_{Z < p ≤ x} 1/p`. -/
theorem tail_partial (Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ x, Z ≤ x →
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
        Sm x / Real.log x - Sm Z / Real.log Z + Real.log (Real.log x) - Real.log (Real.log Z) +
          Real.log 4 * (1 / Real.log Z - 1 / Real.log x) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_filter, sum_Ioc_succ_top hx, ← sum_filter]
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hx
    set L0 := Real.log x with hL0
    set L1 := Real.log ((x + 1 : ℕ) : ℝ) with hL1
    have hL0p : 0 < L0 := Real.log_pos (by linarith)
    have hL01 : L0 ≤ L1 := Real.log_le_log (by linarith) (by push_cast; linarith)
    have hL1p : 0 < L1 := lt_of_lt_of_le hL0p hL01
    have hSm : Sm (x + 1) = Sm x + aP (x + 1) := by
      unfold Sm; rw [sum_range_succ]
    have hterm : (if (x + 1).Prime then (1 : ℝ) / ((x + 1 : ℕ) : ℝ) else 0) = aP (x + 1) / L1 := by
      unfold aP
      split_ifs
      · have hpos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
        rw [← hL1, div_right_comm, div_self hL1p.ne']
      · simp
    rw [hterm, hSm]
    have hS := Sm_le x (by omega)
    have hd : 0 ≤ 1 / L0 - 1 / L1 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hL0p hL01
    have hll : 1 - L0 / L1 ≤ Real.log L1 - Real.log L0 := by
      have := Real.log_le_sub_one_of_pos (show 0 < L0 / L1 by positivity)
      rw [Real.log_div hL0p.ne' hL1p.ne'] at this
      linarith
    have hkey : Sm x * (1 / L0 - 1 / L1) ≤ (L0 + Real.log 4) * (1 / L0 - 1 / L1) :=
      mul_le_mul_of_nonneg_right hS hd
    have e1 : L0 * (1 / L0 - 1 / L1) = 1 - L0 / L1 := by field_simp
    have e2 : (Sm x + aP (x + 1)) / L1 = Sm x / L1 + aP (x + 1) / L1 := add_div _ _ _
    have e3 : Sm x / L1 - Sm x / L0 = - (Sm x * (1 / L0 - 1 / L1)) := by ring
    nlinarith

/-- **Mertens-type tail bound**, uniform in `Z ≤ x`. -/
theorem tail_bound (Z x : ℕ) (hZ : 2 ≤ Z) (hZx : Z ≤ x) :
    ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log x) - Real.log (Real.log Z) + (Real.log 4 + 3) / Real.log Z := by
  have h := tail_partial Z hZ x hZx
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hZx
  have hLZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Sm x / Real.log x ≤ 1 + Real.log 4 / Real.log x := by
    rw [div_le_iff₀ hLx, add_mul, one_mul, div_mul_cancel₀ _ hLx.ne']
    have := Sm_le x (by omega); linarith
  have h2 : 1 - 3 / Real.log Z ≤ Sm Z / Real.log Z := by
    rw [le_div_iff₀ hLZ, sub_mul, one_mul, div_mul_cancel₀ _ hLZ.ne']
    have := Sm_ge Z (by omega); linarith
  have e : Real.log 4 * (1 / Real.log Z - 1 / Real.log x) =
      Real.log 4 / Real.log Z - Real.log 4 / Real.log x := by ring
  have e2 : (Real.log 4 + 3) / Real.log Z = Real.log 4 / Real.log Z + 3 / Real.log Z := add_div _ _ _
  linarith


theorem markov_card (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) (T : ℝ) :
    ((s.filter (fun n => T ≤ f n)).card : ℝ) * T ≤ ∑ n ∈ s, f n := by
  calc ((s.filter (fun n => T ≤ f n)).card : ℝ) * T
      = ∑ _n ∈ s.filter (fun n => T ≤ f n), T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s.filter (fun n => T ≤ f n), f n := sum_le_sum fun n hn => (mem_filter.1 hn).2
    _ ≤ ∑ n ∈ s, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun n hn _ => hf n hn

theorem sum_inv_sq_le (y : ℕ) (hy : 1 ≤ y) :
    ∀ N, y ≤ N → ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hy.trans hN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem sum_inv_sq_le' (y N : ℕ) (hy : 1 ≤ y) :
    ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y := by
  by_cases h : y ≤ N
  · have := sum_inv_sq_le y hy N h
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · push Not at h
    rw [Ioc_eq_empty (by omega)]
    simp



end Erdos1188CoveringSystems


/-!
# Erdős's reciprocal growth question for consecutive sums

Formalization of `results/erdos-consecutive-reciprocal-growth/reciprocal-growth.md`.

Main results (both conditional on `FordHypothesis`, a weakened form of Ford's divisor
estimate (1) in the written proof, which is not in Mathlib):

* `erdos_consecutive_reciprocal_growth`: there is a strictly increasing sequence `a` of
  positive integers, no term of which equals the sum of two or more consecutive terms, and
  constants `c₁, c₂ > 0`, `x₀` with
  `c₁ (log log x)^2 ≤ ∑_{m ∈ range a, m < x} 1/m ≤ c₂ (log log x)^2` for all real `x ≥ x₀`.
* `erdos_consecutive_reciprocal_growth_unbounded`: for such a sequence the ratio of the
  reciprocal sum to `log log x` tends to infinity.

The construction follows the written proof: stages with `X = 2^(5^t)`, each consisting of
`⌊t/K⌋` dense intervals `[M, 2M)` with `M = X^2 D^i`, `D = 2^(4^t)`; each interval receives a
singleton `u` and a core produced by the symmetric-repair lemma `repair` (Section 1 of the
proof), whose windows with reference endpoints are multiples of their length
(`core_count`).  The parameters differ from the written proof (`X_{t+1} = X_t^5` instead of
`X_t^3`, `D = 2^(4^t)`, `M_i = X^2 D^i`), which only changes constants.
-/

namespace ErdosConsecutiveReciprocalGrowth
open Finset


/-- Nonempty prefix sums of a list. -/
def ps : List ℕ → Finset ℕ
  | [] => ∅
  | x :: l => insert x ((ps l).image (x + ·))

/-- All sums of nonempty blocks of consecutive entries of a list. -/
def ws : List ℕ → Finset ℕ
  | [] => ∅
  | x :: l => ps (x :: l) ∪ ws l

/-- Nonempty suffix sums. -/
def ss (l : List ℕ) : Finset ℕ := ps l.reverse

lemma mem_ps_cons {x w : ℕ} {l : List ℕ} :
    w ∈ ps (x :: l) ↔ w = x ∨ ∃ p ∈ ps l, w = x + p := by
  simp [ps, eq_comm]

lemma mem_ws_cons {x w : ℕ} {l : List ℕ} :
    w ∈ ws (x :: l) ↔ w ∈ ps (x :: l) ∨ w ∈ ws l := by
  simp [ws]

lemma mem_ps_append {a b : List ℕ} {w : ℕ} :
    w ∈ ps (a ++ b) ↔ w ∈ ps a ∨ ∃ p ∈ ps b, w = a.sum + p := by
  induction a generalizing w with
  | nil => simp [ps]
  | cons x a ih =>
    simp only [List.cons_append, mem_ps_cons, ih, List.sum_cons]
    constructor
    · rintro (h | ⟨p, hp | ⟨q, hq, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨q, hq, by omega⟩
    · rintro ((h | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr ⟨a.sum + q, Or.inr ⟨q, hq, rfl⟩, by omega⟩

lemma mem_ss_cons {x w : ℕ} {l : List ℕ} :
    w ∈ ss (x :: l) ↔ w ∈ ss l ∨ w = l.sum + x := by
  simp only [ss, List.reverse_cons, mem_ps_append, List.sum_reverse]
  simp [ps]

lemma mem_ws_append {a b : List ℕ} {w : ℕ} :
    w ∈ ws (a ++ b) ↔ w ∈ ws a ∨ w ∈ ws b ∨ ∃ s ∈ ss a, ∃ p ∈ ps b, w = s + p := by
  induction a generalizing w with
  | nil => simp [ws, ss, ps]
  | cons x a ih =>
    rw [List.cons_append, mem_ws_cons, ih, mem_ws_cons]
    have hps : w ∈ ps (x :: (a ++ b)) ↔
        w ∈ ps (x :: a) ∨ ∃ p ∈ ps b, w = (x + a.sum) + p := by
      rw [← List.cons_append, mem_ps_append]; simp
    rw [hps]
    simp only [mem_ss_cons]
    constructor
    · rintro ((h | ⟨p, hp, rfl⟩) | h | h | ⟨s, hs, p, hp, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr ⟨a.sum + x, Or.inr rfl, p, hp, by omega⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨s, Or.inl hs, p, hp, rfl⟩)
    · rintro ((h | h) | h | ⟨s, hs | rfl, p, hp, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨s, hs, p, hp, rfl⟩))
      · exact Or.inl (Or.inr ⟨p, hp, by omega⟩)

lemma card_ps_le (l : List ℕ) : (ps l).card ≤ l.length := by
  induction l with
  | nil => simp [ps]
  | cons x l ih =>
    simp only [ps, List.length_cons]
    exact (card_insert_le _ _).trans (by
      have := card_image_le (s := ps l) (f := (x + ·)); omega)

lemma ps_ge {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, m ≤ x) : ∀ w ∈ ps l, m ≤ w := by
  induction l with
  | nil => simp [ps]
  | cons x l ih =>
    intro w hw
    rcases mem_ps_cons.1 hw with rfl | ⟨p, _, rfl⟩
    · exact h _ (by simp)
    · have := h x (by simp); omega

lemma ps_le_sum {l : List ℕ} : ∀ w ∈ ps l, w ≤ l.sum := by
  induction l with
  | nil => simp [ps]
  | cons x l ih =>
    intro w hw
    rcases mem_ps_cons.1 hw with rfl | ⟨p, hp, rfl⟩
    · simp
    · have := ih p hp; simp; omega

lemma ws_le_sum {l : List ℕ} : ∀ w ∈ ws l, w ≤ l.sum := by
  induction l with
  | nil => simp [ws]
  | cons x l ih =>
    intro w hw
    rcases mem_ws_cons.1 hw with h | h
    · exact ps_le_sum w h
    · have := ih w h; simp; omega

lemma ws_lo {l : List ℕ} {lo : ℕ} (h : ∀ x ∈ l, lo ≤ x) :
    ∀ w ∈ ws l, w ∈ l ∨ 2 * lo ≤ w := by
  induction l with
  | nil => simp [ws]
  | cons x l ih =>
    intro w hw
    rcases mem_ws_cons.1 hw with h1 | h1
    · rcases mem_ps_cons.1 h1 with rfl | ⟨p, hp, rfl⟩
      · exact Or.inl (by simp)
      · have h2 := ps_ge (fun y hy => h y (List.mem_cons_of_mem _ hy)) p hp
        have := h x (by simp); right; omega
    · rcases ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) w h1 with h2 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h2)
      · exact Or.inr h2

/-- Counting small prefix sums when all entries are at least `m`. -/
lemma ps_filter_card {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, m ≤ x) (V : ℕ) :
    ((ps l).filter (· < V)).card * m ≤ V := by
  induction l generalizing V with
  | nil => simp [ps]
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' : ((ps l).filter (· < V - x)).card * m ≤ V - x :=
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (V - x)
    by_cases hV : V ≤ x
    · have : (ps (x :: l)).filter (· < V) = ∅ := by
        apply filter_eq_empty_iff.2
        intro w hw
        rcases mem_ps_cons.1 hw with rfl | ⟨p, _, rfl⟩ <;> omega
      simp [this]
    · have hsub : (ps (x :: l)).filter (· < V) ⊆
          insert x (((ps l).filter (· < V - x)).image (x + ·)) := by
        intro w hw
        rw [mem_filter, mem_ps_cons] at hw
        rcases hw with ⟨rfl | ⟨p, hp, rfl⟩, hlt⟩
        · simp
        · simp only [mem_insert, mem_image, mem_filter]
          right; exact ⟨p, ⟨hp, by omega⟩, rfl⟩
      have h1 := card_le_card hsub
      have h2 := card_insert_le x (((ps l).filter (· < V - x)).image (x + ·))
      have h3 := card_image_le (s := (ps l).filter (· < V - x)) (f := (x + ·))
      have : ((ps (x :: l)).filter (· < V)).card ≤ ((ps l).filter (· < V - x)).card + 1 := by
        omega
      calc ((ps (x :: l)).filter (· < V)).card * m
          ≤ (((ps l).filter (· < V - x)).card + 1) * m := Nat.mul_le_mul_right _ this
        _ = ((ps l).filter (· < V - x)).card * m + m := Nat.succ_mul _ _
        _ ≤ V := by omega

/-! Windows of `map c (range' s n)`. -/

lemma mem_ps_range' (c : ℕ → ℕ) (n : ℕ) : ∀ (s w : ℕ),
    w ∈ ps ((List.range' s n).map c) ↔ ∃ j, s < j ∧ j ≤ s + n ∧ w = ∑ k ∈ Ico s j, c k := by
  induction n with
  | zero => intro s w; simp [ps]; intro j h1 h2; omega
  | succ n ih =>
    intro s w
    rw [List.range'_succ, List.map_cons, mem_ps_cons]
    simp_rw [ih]
    constructor
    · rintro (rfl | ⟨p, ⟨j, h1, h2, rfl⟩, rfl⟩)
      · exact ⟨s + 1, by omega, by omega, by simp⟩
      · refine ⟨j, by omega, by omega, ?_⟩
        rw [Finset.sum_eq_sum_Ico_succ_bot (show s < j by omega)]
    · rintro ⟨j, h1, h2, rfl⟩
      by_cases hj : j = s + 1
      · left; subst hj; simp
      · right
        refine ⟨∑ k ∈ Ico (s + 1) j, c k, ⟨j, by omega, by omega, rfl⟩, ?_⟩
        rw [Finset.sum_eq_sum_Ico_succ_bot (show s < j by omega)]

lemma mem_ws_range' (c : ℕ → ℕ) (n : ℕ) : ∀ (s w : ℕ),
    w ∈ ws ((List.range' s n).map c) ↔
      ∃ i j, s ≤ i ∧ i < j ∧ j ≤ s + n ∧ w = ∑ k ∈ Ico i j, c k := by
  induction n with
  | zero => intro s w; simp [ws]; intro i j h1 h2 h3; omega
  | succ n ih =>
    intro s w
    rw [List.range'_succ, List.map_cons, mem_ws_cons, ← List.map_cons, ← List.range'_succ,
      mem_ps_range', ih]
    constructor
    · rintro (⟨j, h1, h2, rfl⟩ | ⟨i, j, h1, h2, h3, rfl⟩)
      · exact ⟨s, j, le_rfl, h1, h2, rfl⟩
      · exact ⟨i, j, by omega, h2, by omega, rfl⟩
    · rintro ⟨i, j, h1, h2, h3, rfl⟩
      by_cases hi : i = s
      · subst hi; left; exact ⟨j, h2, h3, rfl⟩
      · right; exact ⟨i, j, by omega, h2, by omega, rfl⟩

/-! Admissibility. -/

/-- No entry equals a sum of a block of consecutive earlier entries. -/
def Adm (l : List ℕ) : Prop := ∀ m (h : m < l.length), l[m] ∉ ws (l.take m)

lemma adm_nil : Adm [] := by intro m h; simp at h

lemma adm_append {l b : List ℕ} (hl : Adm l)
    (hb : ∀ m (h : m < b.length), b[m] ∉ ws (l ++ b.take m)) : Adm (l ++ b) := by
  intro m hm
  by_cases h : m < l.length
  · rw [List.getElem_append_left h, List.take_append, show m - l.length = 0 by omega,
      List.take_zero, List.append_nil]
    exact hl m h
  · obtain ⟨j, rfl⟩ : ∃ j, m = l.length + j := ⟨m - l.length, by omega⟩
    have hj : j < b.length := by simp at hm; omega
    rw [List.getElem_append_right (by omega), List.take_append, List.take_of_length_le (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact hb j hj

lemma adm_take {l : List ℕ} (hl : Adm l) (n : ℕ) : Adm (l.take n) := by
  intro m hm
  simp only [List.length_take] at hm
  rw [List.getElem_take, List.take_take, min_eq_left (by omega)]
  exact hl m (by omega)



/-- The reference arithmetic progression `a + 1, a + 5, a + 9, ...`. -/
def refv (a ℓ : ℕ) : ℕ := a + 1 + 4 * ℓ

/-- Output specification of the symmetric-repair lemma. -/
def RepairSpec (a N : ℕ) (T : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ ℓ < N, a ≤ c ℓ ∧ c ℓ < a + 4 * N ∧ c ℓ ∉ T) ∧
  (∀ ℓ ℓ', ℓ < ℓ' → ℓ' < N → c ℓ < c ℓ') ∧
  (∑ ℓ ∈ range N, c ℓ = ∑ ℓ ∈ range N, refv a ℓ) ∧
  ∃ E : Finset ℕ, E.card ≤ 4 * (T ∩ Ico a (a + 4 * N)).card ∧
    ∀ p ≤ N, p ∉ E → ∑ ℓ ∈ range p, c ℓ = ∑ ℓ ∈ range p, refv a ℓ

lemma repair_ref (a N : ℕ) (T : Finset ℕ) (h : T ∩ Ico a (a + 4 * N) = ∅) :
    RepairSpec a N T (refv a) := by
  refine ⟨fun ℓ hℓ => ⟨by unfold refv; omega, by unfold refv; omega, ?_⟩,
    fun ℓ ℓ' h1 _ => by unfold refv; omega, rfl, ∅, by simp, fun _ _ _ => rfl⟩
  intro hT
  have : refv a ℓ ∈ T ∩ Ico a (a + 4 * N) := by
    rw [mem_inter, mem_Ico]; exact ⟨hT, by unfold refv; omega, by unfold refv; omega⟩
  rw [h] at this; simp at this

lemma refv_shift (a h ℓ : ℕ) : refv a (h + ℓ) = refv (a + 4 * h) ℓ := by
  unfold refv; ring

lemma sum_refv_range (a n : ℕ) :
    (∑ ℓ ∈ range (n + 1), refv a ℓ) = (n + 1) * (a + 2 * n + 1) := by
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  have : ∑ ℓ ∈ range (n + 1), refv a ℓ = (n + 1) * (a + 1) + 4 * ∑ ℓ ∈ range (n + 1), ℓ := by
    unfold refv; rw [sum_add_distrib, ← mul_sum]; simp
  rw [this]
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

lemma repair (m : ℕ) : ∀ (a : ℕ) (T : Finset ℕ),
    2 * (T ∩ Ico a (a + 4 * 2 ^ m)).card ≤ 2 ^ m →
    ∃ c : ℕ → ℕ, RepairSpec a (2 ^ m) T c := by
  induction m with
  | zero =>
    intro a T hT
    refine ⟨refv a, repair_ref a _ T ?_⟩
    apply card_eq_zero.1; simp only [pow_zero] at hT ⊢; omega
  | succ m ih =>
    intro a T hT
    set h := 2 ^ m with hh
    have hpos : 0 < h := by positivity
    have hN : 2 ^ (m + 1) = 2 * h := by rw [pow_succ]; ring
    rw [hN] at hT ⊢
    set T1 := T ∩ Ico a (a + 4 * h)
    set T2 := T ∩ Ico (a + 4 * h) (a + 4 * h + 4 * h)
    have hsplit : (T ∩ Ico a (a + 4 * (2 * h))).card = T1.card + T2.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext x
        by_cases hx : x ∈ T
        · simp only [T1, T2, mem_union, mem_inter, mem_Ico, hx, true_and]; omega
        · simp [T1, T2, hx]
      · rw [disjoint_left]; intro x h1 h2; simp [T1, T2] at h1 h2; omega
    by_cases hgood : 2 * T1.card ≤ h ∧ 2 * T2.card ≤ h
    · obtain ⟨c1, hr1, hm1, ht1, E1, hE1, hs1⟩ := ih a T hgood.1
      obtain ⟨c2, hr2, hm2, ht2, E2, hE2, hs2⟩ := ih (a + 4 * h) T hgood.2
      refine ⟨fun ℓ => if ℓ < h then c1 ℓ else c2 (ℓ - h), ?_, ?_, ?_, ?_⟩
      · intro ℓ hℓ
        by_cases hl : ℓ < h
        · simp only [hl, ↓reduceIte]; have := hr1 ℓ hl; exact ⟨this.1, by omega, this.2.2⟩
        · simp only [hl, ↓reduceIte]; have := hr2 (ℓ - h) (by omega)
          exact ⟨by omega, by omega, this.2.2⟩
      · intro ℓ ℓ' h1 h2
        by_cases hl : ℓ < h <;> by_cases hl' : ℓ' < h <;> simp only [hl, hl', ↓reduceIte]
        · exact hm1 ℓ ℓ' h1 hl'
        · have := (hr1 ℓ hl).2.1; have := (hr2 (ℓ' - h) (by omega)).1; omega
        · omega
        · exact hm2 _ _ (by omega) (by omega)
      · rw [show 2 * h = h + h by ring, sum_range_add, sum_range_add]
        have e1 : ∑ x ∈ range h, (if x < h then c1 x else c2 (x - h)) = ∑ x ∈ range h, c1 x :=
          sum_congr rfl (fun x hx => by simp [mem_range.1 hx])
        have e2 : ∑ x ∈ range h, (if h + x < h then c1 (h + x) else c2 (h + x - h)) =
            ∑ x ∈ range h, c2 x := sum_congr rfl (fun x _ => by simp)
        rw [e1, e2, ht1, ht2]
        simp only [refv_shift]
      · refine ⟨E1 ∪ E2.image (· + h), ?_, ?_⟩
        · calc (E1 ∪ E2.image (· + h)).card ≤ E1.card + (E2.image (· + h)).card :=
                card_union_le _ _
            _ ≤ E1.card + E2.card := by have := card_image_le (s := E2) (f := (· + h)); omega
            _ ≤ 4 * (T ∩ Ico a (a + 4 * (2 * h))).card := by
              rw [hsplit]
              have e1 : T1.card = (T ∩ Ico a (a + 4 * h)).card := rfl
              have e2 : T2.card = (T ∩ Ico (a + 4 * h) (a + 4 * h + 4 * h)).card := rfl
              omega
        · intro p hp hpE
          by_cases hph : p ≤ h
          · have e : ∑ x ∈ range p, (if x < h then c1 x else c2 (x - h)) =
                ∑ x ∈ range p, c1 x := sum_congr rfl (fun x hx => by
                  simp [show x < h by have := mem_range.1 hx; omega])
            rw [e]
            exact hs1 p hph (fun hh' => hpE (mem_union_left _ hh'))
          · obtain ⟨q, rfl⟩ : ∃ q, p = h + q := ⟨p - h, by omega⟩
            have hq : q ∉ E2 := fun hq => hpE (mem_union_right _ (mem_image.2 ⟨q, hq, by ring⟩))
            rw [sum_range_add, sum_range_add]
            have e1 : ∑ x ∈ range h, (if x < h then c1 x else c2 (x - h)) =
                ∑ x ∈ range h, c1 x := sum_congr rfl (fun x hx => by simp [mem_range.1 hx])
            have e2 : ∑ x ∈ range q, (if h + x < h then c1 (h + x) else c2 (h + x - h)) =
                ∑ x ∈ range q, c2 x := sum_congr rfl (fun x _ => by simp)
            rw [e1, e2, ht1, hs2 q (by omega) hq]
            simp only [refv_shift]
    · -- symmetric pairs around the centre `z`
      have hbad : h < 2 * (T ∩ Ico a (a + 4 * (2 * h))).card := by rw [hsplit]; omega
      set z := a + 4 * h - 1 with hz
      set I := Icc 1 (4 * h - 1)
      set G0 := I.filter (fun d => z - d ∉ T ∧ z + d ∉ T)
      have hbadcard : (I.filter (fun d => ¬ (z - d ∉ T ∧ z + d ∉ T))).card ≤ h := by
        have hsub : I.filter (fun d => ¬ (z - d ∉ T ∧ z + d ∉ T)) ⊆
            (T ∩ Ico a (a + 4 * (2 * h))).image (fun x => if x ≤ z then z - x else x - z) := by
          intro d hd
          simp only [mem_filter, I, mem_Icc, not_and, not_not] at hd
          rw [mem_image]
          by_cases hzd : z - d ∈ T
          · refine ⟨z - d, ?_, ?_⟩
            · rw [mem_inter, mem_Ico]; exact ⟨hzd, by omega, by omega⟩
            · simp only [show z - d ≤ z by omega, ↓reduceIte]; omega
          · have := hd.2 hzd
            refine ⟨z + d, ?_, ?_⟩
            · rw [mem_inter, mem_Ico]; exact ⟨this, by omega, by omega⟩
            · simp only [show ¬ z + d ≤ z by omega, ↓reduceIte]; omega
        have := card_le_card hsub
        have := card_image_le (s := T ∩ Ico a (a + 4 * (2 * h)))
          (f := fun x => if x ≤ z then z - x else x - z)
        omega
      have hG0 : h ≤ G0.card := by
        have h1 := card_filter_add_card_filter_not
          (s := I) (fun d => z - d ∉ T ∧ z + d ∉ T)
        have h2 : I.card = 4 * h - 1 := by simp [I]
        have h3 : G0.card = (I.filter (fun d => z - d ∉ T ∧ z + d ∉ T)).card := rfl
        omega
      obtain ⟨G, hGsub, hGcard⟩ := exists_subset_card_eq hG0
      have hGmem : ∀ d ∈ G, 1 ≤ d ∧ d ≤ 4 * h - 1 ∧ z - d ∉ T ∧ z + d ∉ T := by
        intro d hd
        have := hGsub hd
        simp only [G0, mem_filter, I, mem_Icc] at this
        exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
      set V := G.image (z - ·) ∪ G.image (z + ·) with hV
      have hdisj : Disjoint (G.image (z - ·)) (G.image (z + ·)) := by
        rw [disjoint_left]
        intro v h1 h2
        obtain ⟨d, hd, rfl⟩ := mem_image.1 h1
        obtain ⟨d', hd', he⟩ := mem_image.1 h2
        have := hGmem d hd; have := hGmem d' hd'; omega
      have hinj1 : Set.InjOn (z - ·) (G : Set ℕ) := by
        intro d hd d' hd' he
        have := hGmem d hd; have := hGmem d' hd'; simp only at he; omega
      have hinj2 : Set.InjOn (z + ·) (G : Set ℕ) := by
        intro d _ d' _ he; simp only at he; omega
      have hVcard : V.card = 2 * h := by
        rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj1,
          card_image_of_injOn hinj2, hGcard]; ring
      have hVsum : ∑ v ∈ V, v = 2 * h * z := by
        rw [sum_union hdisj, sum_image hinj1, sum_image hinj2, ← sum_add_distrib]
        rw [sum_congr rfl (g := fun _ => 2 * z) (fun d hd => by
          have := hGmem d hd; omega)]
        simp [hGcard]; ring
      have hVmem : ∀ v ∈ V, a ≤ v ∧ v < a + 4 * (2 * h) ∧ v ∉ T := by
        intro v hv
        rcases mem_union.1 hv with h1 | h1
        · obtain ⟨d, hd, rfl⟩ := mem_image.1 h1
          have := hGmem d hd; exact ⟨by omega, by omega, this.2.2.1⟩
        · obtain ⟨d, hd, rfl⟩ := mem_image.1 h1
          have := hGmem d hd; exact ⟨by omega, by omega, this.2.2.2⟩
      let e := V.orderEmbOfFin hVcard
      have htot : ∑ ℓ ∈ range (2 * h), (if hl : ℓ < 2 * h then e ⟨ℓ, hl⟩ else 0) =
          ∑ ℓ ∈ range (2 * h), refv a ℓ := by
        have hsumV : ∑ ℓ ∈ range (2 * h), (if hl : ℓ < 2 * h then e ⟨ℓ, hl⟩ else 0) =
            ∑ v ∈ V, v := by
          apply sum_bij (fun ℓ hℓ => e ⟨ℓ, mem_range.1 hℓ⟩)
          · intro ℓ hℓ; exact V.orderEmbOfFin_mem hVcard _
          · intro ℓ₁ h₁ ℓ₂ h₂ he
            have := e.injective he; simpa using this
          · intro v hv
            have : v ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]; exact hv
            obtain ⟨i, hi⟩ := this
            exact ⟨i.val, mem_range.2 i.isLt, by simpa using hi⟩
          · intro ℓ hℓ; simp [mem_range.1 hℓ]
        rw [hsumV, hVsum]
        obtain ⟨n, hn⟩ : ∃ n, 2 * h = n + 1 := ⟨2 * h - 1, by omega⟩
        rw [hn, sum_refv_range]
        have : z = a + 2 * n + 1 := by omega
        rw [this]
      refine ⟨fun ℓ => if hl : ℓ < 2 * h then e ⟨ℓ, hl⟩ else 0, ?_, ?_, htot, ?_⟩
      · intro ℓ hℓ
        simp only [hℓ, ↓reduceDIte]
        exact hVmem _ (V.orderEmbOfFin_mem hVcard _)
      · intro ℓ ℓ' h1 h2
        simp only [h2, show ℓ < 2 * h by omega, ↓reduceDIte]
        exact e.strictMono (by simp [Fin.lt_def, h1])
      · refine ⟨Ioo 0 (2 * h), ?_, ?_⟩
        · simp; omega
        · intro p hp hpE
          simp only [mem_Ioo, not_and, not_lt] at hpE
          rcases Nat.eq_zero_or_pos p with rfl | hp0
          · simp
          · have : p = 2 * h := by have := hpE hp0; omega
            subst this
            exact htot

/-- `m` has a divisor `r` with `y < r ≤ 8 y`. -/
def HasDivIn (y m : ℕ) : Prop := ∃ r ∈ Ioc y (8 * y), r ∣ m

instance (y : ℕ) : DecidablePred (HasDivIn y) := fun m => by
  unfold HasDivIn; infer_instance

lemma sum_refv_Ico (a i r : ℕ) :
    (∑ ℓ ∈ Ico i (i + r), refv a ℓ) + 2 * r = r * (a + 1 + 4 * i + 2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show i + (r + 1) = (i + r) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    unfold refv at ih ⊢
    nlinarith [ih]

lemma dvd_sum_refv_Ico (a i r : ℕ) : r ∣ ∑ ℓ ∈ Ico i (i + r), refv a ℓ := by
  have h := sum_refv_Ico a i r
  have h1 : r ∣ (∑ ℓ ∈ Ico i (i + r), refv a ℓ) + 2 * r := by rw [h]; exact dvd_mul_right _ _
  exact (Nat.dvd_add_right (dvd_mul_left r 2)).1 (by rwa [add_comm] at h1)

/-- Windows of a repaired core landing in `[Mp, 2 Mp)`: those whose endpoints have reference
prefix sums are multiples of their length, and the remaining ones have an exceptional
endpoint. -/
lemma core_count (c : ℕ → ℕ) (a N : ℕ) (E : Finset ℕ)
    (hE : ∀ p ≤ N, p ∉ E → ∑ ℓ ∈ range p, c ℓ = ∑ ℓ ∈ range p, refv a ℓ)
    (hlo : ∀ ℓ < N, a ≤ c ℓ)
    (Mp y ρ : ℕ) (ha : 0 < a) (hρ : 2 * Mp ≤ ρ * a) (hρy : ρ ≤ 8 * y)
    (hy : y * (a + 4 * N) ≤ Mp) :
    ((ws ((List.range' 0 N).map c)).filter (fun w => Mp ≤ w ∧ w < 2 * Mp)).card ≤
      ((Icc 1 (2 * Mp)).filter (HasDivIn y)).card +
        2 * (ρ * E.card) := by
  set B1 := (E ×ˢ range ρ).image (fun pr => ∑ k ∈ Ico pr.1 (pr.1 + pr.2), c k)
  set B2 := (E ×ˢ range ρ).image (fun pr => ∑ k ∈ Ico (pr.1 - pr.2) pr.1, c k)
  set A := (Icc 1 (2 * Mp)).filter (HasDivIn y) with hA
  have hsub : (ws ((List.range' 0 N).map c)).filter (fun w => Mp ≤ w ∧ w < 2 * Mp) ⊆
      A ∪ (B1 ∪ B2) := by
    intro w hw
    rw [mem_filter, mem_ws_range'] at hw
    obtain ⟨⟨i, j, -, hij, hjN, rfl⟩, hw1, hw2⟩ := hw
    obtain ⟨r, rfl⟩ : ∃ r, j = i + r := ⟨j - i, by omega⟩
    -- length bound
    have hlow : r * a ≤ ∑ k ∈ Ico i (i + r), c k := by
      have := Finset.card_nsmul_le_sum (Ico i (i + r)) c a (fun k hk => by
        rw [mem_Ico] at hk; exact hlo k (by omega))
      simpa using this
    have hrρ : r < ρ := by
      by_contra hcon
      have : ρ * a ≤ r * a := Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hiE : i ∈ E
    · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(i, r), ?_, rfl⟩))
      rw [mem_product, mem_range]; exact ⟨hiE, hrρ⟩
    by_cases hjE : i + r ∈ E
    · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(i + r, r), ?_, ?_⟩))
      · rw [mem_product, mem_range]; exact ⟨hjE, hrρ⟩
      · simp
    · apply mem_union_left
      have heq : ∑ k ∈ Ico i (i + r), c k = ∑ k ∈ Ico i (i + r), refv a k := by
        have h1 := hE i (by omega) hiE
        have h2 := hE (i + r) (by omega) hjE
        have e1 := Finset.sum_range_add_sum_Ico c (show i ≤ i + r by omega)
        have e2 := Finset.sum_range_add_sum_Ico (refv a) (show i ≤ i + r by omega)
        omega
      rw [heq] at hw1 hw2 ⊢
      have hup : ∑ k ∈ Ico i (i + r), refv a k ≤ r * (a + 4 * N - 1) := by
        have := Finset.sum_le_card_nsmul (Ico i (i + r)) (refv a) (a + 4 * N - 1)
          (fun k hk => by rw [mem_Ico] at hk; unfold refv; omega)
        simpa using this
      have hry : y < r := by
        by_contra hcon
        have : r * (a + 4 * N - 1) ≤ y * (a + 4 * N - 1) := Nat.mul_le_mul_right _ (by omega)
        have : r ≠ 0 := by rintro rfl; simp at hw1; omega
        have : y * (a + 4 * N - 1) < y * (a + 4 * N) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rw [hA, mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, r, mem_Ioc.2 ⟨hry, by omega⟩, dvd_sum_refv_Ico a i r⟩

  calc _ ≤ (A ∪ (B1 ∪ B2)).card := card_le_card hsub
    _ ≤ A.card + (B1.card + B2.card) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ A.card + 2 * (ρ * E.card) := by
        have h1 : B1.card ≤ ρ * E.card := (card_image_le).trans (by rw [card_product]; simp [mul_comm])
        have h2 : B2.card ≤ ρ * E.card := (card_image_le).trans (by rw [card_product]; simp [mul_comm])
        omega



lemma combine {X M M' R A φ W w1 w2 w3 w4 e t s1 s2 s2' s3 s3' : ℝ}
    (hX : 128 ≤ X) (hM : X ^ 2 ≤ M) (hM' : M' ≤ X ^ 3) (hRM : R * M = M') (hR : 0 ≤ R)
    (hW : W ≤ w1 + w2 + w3 + w4) (h1 : w1 ≤ A * M') (hw2 : 0 ≤ w2) (h2 : w2 * X ^ 2 ≤ 2 * M')
    (h3 : w3 ≤ φ * M' + 4 * R * e) (he : e ≤ 4 * t) (ht : t ≤ s1 + s2) (hs1 : s1 ≤ A * M)
    (hs2 : s2 ≤ X + s2') (hs2' : s2' * X ^ 2 ≤ 2 * M) (h4 : w4 ≤ s3 * w2)
    (hs3 : s3 ≤ X + s3') (hs3' : s3' * X ^ 2 ≤ 2 * M') :
    W ≤ (17 * A + (φ + 64 / X)) * M' := by
  have hX0 : 0 < X := by linarith
  have hX2 : 0 < X ^ 2 := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le hX2 hM
  have hM'0 : 0 ≤ M' := by rw [← hRM]; positivity
  set q := M' / X with hq
  set r := M' / X ^ 2 with hr
  have hq0 : 0 ≤ q := by positivity
  have hrq : r * X = q := by rw [hr, hq]; field_simp
  have hrq' : r ≤ q / 128 := by
    have : r * 128 ≤ r * X := mul_le_mul_of_nonneg_left hX (by positivity)
    linarith
  have hqX : q * X = M' := by rw [hq]; field_simp
  have hrX2 : r * X ^ 2 = M' := by rw [hr]; field_simp
  -- w2 and s3'
  have hw2' : w2 ≤ 2 * r := by
    have : w2 * X ^ 2 ≤ 2 * r * X ^ 2 := by rw [mul_assoc, hrX2]; exact h2
    exact le_of_mul_le_mul_right this hX2
  have hs3'' : s3' ≤ 2 * r := by
    have : s3' * X ^ 2 ≤ 2 * r * X ^ 2 := by rw [mul_assoc, hrX2]; exact hs3'
    exact le_of_mul_le_mul_right this hX2
  -- r * r ≤ q / X... : M'^2/X^4 ≤ M'/X
  have hrr : r * r ≤ q := by
    have h5 : r * r * X ^ 4 = M' * M' := by
      calc r * r * X ^ 4 = (r * X ^ 2) * (r * X ^ 2) := by ring
        _ = M' * M' := by rw [hrX2]
    have h6 : M' * M' ≤ q * X ^ 4 := by
      calc M' * M' ≤ M' * X ^ 3 := mul_le_mul_of_nonneg_left hM' hM'0
        _ = q * X ^ 4 := by rw [← hqX]; ring
    have hX4 : 0 < X ^ 4 := by positivity
    exact le_of_mul_le_mul_right (by linarith) hX4
  have h4' : w4 ≤ (X + 2 * r) * (2 * r) :=
    h4.trans (mul_le_mul (by linarith) hw2' hw2 (by linarith))
  have h4'' : (X + 2 * r) * (2 * r) ≤ 2 * q + 4 * q := by
    have : (X + 2 * r) * (2 * r) = 2 * (r * X) + 4 * (r * r) := by ring
    rw [this, hrq]; linarith
  -- w3
  have hRs2' : R * s2' ≤ 2 * r := by
    have : R * s2' * X ^ 2 ≤ 2 * r * X ^ 2 := by
      rw [mul_assoc 2 r, hrX2, mul_assoc]
      calc R * (s2' * X ^ 2) ≤ R * (2 * M) := mul_le_mul_of_nonneg_left hs2' hR
        _ = 2 * M' := by rw [← hRM]; ring
    exact le_of_mul_le_mul_right this hX2
  have hRX : R * X ≤ q := by
    have : R * X * X ≤ q * X := by
      rw [hqX, ← hRM]
      calc R * X * X = R * X ^ 2 := by ring
        _ ≤ R * M := mul_le_mul_of_nonneg_left hM hR
    exact le_of_mul_le_mul_right this hX0
  have hRs1 : R * s1 ≤ A * M' := by
    calc R * s1 ≤ R * (A * M) := mul_le_mul_of_nonneg_left hs1 hR
      _ = A * M' := by rw [← hRM]; ring
  have hRe : R * e ≤ R * (4 * t) := mul_le_mul_of_nonneg_left he hR
  have hRt : R * t ≤ R * (s1 + s2) := mul_le_mul_of_nonneg_left ht hR
  have hRs2 : R * s2 ≤ R * (X + s2') := mul_le_mul_of_nonneg_left hs2 hR
  have hfin : (17 * A + (φ + 64 / X)) * M' = 17 * (A * M') + φ * M' + 64 * q := by
    rw [hq]; ring
  rw [hfin]
  nlinarith


/-! ## Reciprocal sums and stage parameters -/

/-- Sum of reciprocals of the entries of a list. -/
noncomputable def recip (l : List ℕ) : ℝ := (l.map (fun n : ℕ => (1 : ℝ) / (n : ℝ))).sum

lemma recip_append (a b : List ℕ) : recip (a ++ b) = recip a + recip b := by
  simp [recip]

lemma recip_cons (x : ℕ) (l : List ℕ) : recip (x :: l) = 1 / (x : ℝ) + recip l := by
  simp [recip]

lemma recip_bounds {l : List ℕ} {lo hi : ℝ} (hlo : 0 < lo)
    (h : ∀ x ∈ l, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ hi) :
    l.length * (1 / hi) ≤ recip l ∧ recip l ≤ l.length * (1 / lo) := by
  induction l with
  | nil => simp [recip]
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    rw [recip_cons]
    have h1 : 1 / hi ≤ 1 / (x : ℝ) := one_div_le_one_div_of_le (by linarith) hx.2
    have h2 : 1 / (x : ℝ) ≤ 1 / lo := one_div_le_one_div_of_le hlo hx.1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith

lemma length_le_sum {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp; omega

lemma ss_append_filter_card (F Q : List ℕ) (V : ℕ) :
    ((ss (F ++ Q)).filter (· < V)).card ≤ F.length + ((ps Q.reverse).filter (· < V)).card := by
  have hsub : (ss (F ++ Q)).filter (· < V) ⊆
      ((ps Q.reverse).filter (· < V)) ∪ (ps F.reverse).image (Q.reverse.sum + ·) := by
    intro w hw
    rw [mem_filter, ss, List.reverse_append, mem_ps_append] at hw
    rcases hw with ⟨h | ⟨p, hp, rfl⟩, hlt⟩
    · exact mem_union_left _ (mem_filter.2 ⟨h, hlt⟩)
    · exact mem_union_right _ (mem_image.2 ⟨p, hp, rfl⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((ps Q.reverse).filter (· < V)).card + ((ps F.reverse).image (Q.reverse.sum + ·)).card :=
        card_union_le _ _
    _ ≤ ((ps Q.reverse).filter (· < V)).card + F.length := by
        have := card_image_le (s := ps F.reverse) (f := (Q.reverse.sum + ·))
        have := card_ps_le F.reverse
        simp only [List.length_reverse] at this
        omega
    _ = _ := by ring

lemma cR_le_add {a b c : ℕ} (h : a ≤ b + c) : (a : ℝ) ≤ b + c := by exact_mod_cast h
lemma cR_le_add4 {a b c d e : ℕ} (h : a ≤ b + c + d + e) : (a : ℝ) ≤ b + c + d + e := by
  exact_mod_cast h
lemma cR_le_cmul {a b : ℕ} (k : ℕ) (h : a ≤ k * b) : (a : ℝ) ≤ k * b := by exact_mod_cast h
lemma cR_mul_sq_le {a X M : ℕ} (h : a * X ^ 2 ≤ 2 * M) : (a : ℝ) * X ^ 2 ≤ 2 * M := by
  exact_mod_cast h
lemma cR_sq_le {X M : ℕ} (h : X ^ 2 ≤ M) : (X : ℝ) ^ 2 ≤ M := by exact_mod_cast h
lemma cR_cube_le {X M : ℕ} (h : M ≤ X ^ 3) : (M : ℝ) ≤ X ^ 3 := by exact_mod_cast h
lemma cR_le_add_mul {a f R e : ℕ} (h : a ≤ f + 2 * (2 * R * e)) :
    (a : ℝ) ≤ f + 2 * (2 * R * e) := by exact_mod_cast h
lemma cR_le_mul {a b c : ℕ} (h : a ≤ b * c) : (a : ℝ) ≤ b * c := by exact_mod_cast h

/-- The scale `X^2 D^i` of the `i`-th interval of a stage, with `X = 2^x`, `D = 2^d`. -/
def Mb (x d i : ℕ) : ℕ := 2 ^ (2 * x + d * i)

/-- The error parameter of a stage. -/
noncomputable def cst (C δ : ℝ) (x d : ℕ) : ℝ :=
  2 * C / (((d : ℝ) - 1) * Real.log 2) ^ δ + 64 / (2 : ℝ) ^ x

/-- The weakened form (1) of Ford's estimate for integers with a divisor in `(y, 8y]`. -/
def FordBound (C δ : ℝ) (y₀ : ℕ) : Prop :=
  ∀ y Z : ℕ, y₀ ≤ y → y ^ 2 ≤ Z →
    (((Icc 1 Z).filter (HasDivIn y)).card : ℝ) ≤ C * Z / Real.log y ^ δ

/-- Numerical hypotheses for one stage. -/
structure StageHyp (C δ : ℝ) (y₀ x d k : ℕ) : Prop where
  hC : 0 ≤ C
  hδ : 0 ≤ δ
  hd : 2 ≤ d
  hx : 7 ≤ x
  hdk : 2 * d * k + 1 ≤ x
  hy0 : y₀ ≤ 2 ^ (d - 1)
  hc : cst C δ x d * 17 ^ k ≤ 1 / 2
  hFord : FordBound C δ y₀

/-- Invariant after the first `i` intervals of a stage have been appended to `F`. -/
def BInv (C δ : ℝ) (x d k : ℕ) (F : List ℕ) (i : ℕ) (Q : List ℕ) : Prop :=
  (∀ q ∈ Q, 2 ^ (2 * x) ≤ q ∧ q < Mb x d i) ∧ (F ++ Q).Pairwise (· < ·) ∧ Adm (F ++ Q) ∧
  Q.sum ≤ Mb x d i ^ 2 ∧ (i : ℝ) / 16 ≤ recip Q ∧ recip Q ≤ i ∧
  ∀ i', i ≤ i' → i' < k →
    (((ws (F ++ Q)).filter (fun w => Mb x d i' ≤ w ∧ w < 2 * Mb x d i')).card : ℝ) ≤
      cst C δ x d * (17 ^ i - 1) / 16 * Mb x d i'

lemma Mb_ge (x d i : ℕ) : 2 ^ (2 * x) ≤ Mb x d i :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma Mb_mul (x d i i' : ℕ) (h : i ≤ i') : Mb x d i' = Mb x d i * 2 ^ (d * (i' - i)) := by
  unfold Mb; rw [← pow_add]; congr 1
  have : d * i' = d * i + d * (i' - i) := by rw [← Nat.mul_add]; congr 1; omega
  omega

lemma Mb_le {x d k i : ℕ} (hdk : 2 * d * k + 1 ≤ x) (hi : i ≤ k) : Mb x d i ≤ 2 ^ (3 * x) := by
  unfold Mb; apply Nat.pow_le_pow_right (by norm_num)
  have : d * i ≤ d * k := Nat.mul_le_mul_left _ hi
  nlinarith

lemma mem_coreL {c : ℕ → ℕ} {N w : ℕ} :
    w ∈ (List.range' 0 N).map c ↔ ∃ ℓ < N, c ℓ = w := by
  simp [List.mem_range'_1]

lemma pairwise_coreL {c : ℕ → ℕ} {N : ℕ} (hcm : ∀ ℓ ℓ', ℓ < ℓ' → ℓ' < N → c ℓ < c ℓ') :
    ((List.range' 0 N).map c).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' (s := 0) (n := N))
  intro a b _ hb hab
  rw [List.mem_range'_1] at hb
  exact hcm a b hab (by omega)

lemma take_coreL (c : ℕ → ℕ) {N j : ℕ} (h : j ≤ N) :
    ((List.range' 0 N).map c).take j = (List.range' 0 j).map c := by
  rw [← List.map_take, List.take_range'_of_length_ge h]

lemma block_step {C δ : ℝ} {y₀ x d k : ℕ} (H : StageHyp C δ y₀ x d k)
    {F : List ℕ} (hFs : F.sum < 2 ^ x) (hFpos : ∀ f ∈ F, 0 < f) {i : ℕ} (hi : i < k)
    {Q : List ℕ} (hQ : BInv C δ x d k F i Q) : ∃ Q', BInv C δ x d k F (i + 1) Q' := by
  obtain ⟨hQr, hQp, hQa, hQs, hQr1, hQr2, hQc⟩ := hQ
  have hx := H.hx
  have hd := H.hd
  have hdk := H.hdk
  set X := 2 ^ x with hXdef
  set e := 2 * x + d * i - 3 with he
  set N := 2 ^ e with hNdef
  set M := Mb x d i with hMdef
  have hMN : M = 8 * N := by
    rw [hMdef, Mb, hNdef, show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hXX : X ^ 2 = 2 ^ (2 * x) := by rw [hXdef, ← pow_mul]; ring_nf
  have hXM : X ^ 2 ≤ M := hXX ▸ Mb_ge x d i
  have hX128 : 128 ≤ X := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hN16X : 16 * X ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by omega
  set L := F ++ Q with hL
  -- the error parameter
  set c0 := cst C δ x d with hc0
  have hdpos : (0 : ℝ) < ((d : ℝ) - 1) * Real.log 2 := by
    apply mul_pos _ (Real.log_pos (by norm_num))
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc00 : 0 ≤ c0 := by
    rw [hc0, cst]
    have := H.hC
    positivity
  have h17 : (17 : ℝ) ^ i ≤ 17 ^ k := pow_le_pow_right₀ (by norm_num) hi.le
  have h17' : (1 : ℝ) ≤ 17 ^ i := one_le_pow₀ (by norm_num)
  set A := c0 * (17 ^ i - 1) / 16 with hA
  have hA0 : 0 ≤ A := by rw [hA]; apply div_nonneg _ (by norm_num); nlinarith
  have hA1 : A ≤ 1 / 32 := by
    have := H.hc
    rw [hA]
    have : c0 * (17 ^ i - 1) ≤ c0 * 17 ^ k := mul_le_mul_of_nonneg_left (by linarith) hc00
    rw [div_le_iff₀ (by norm_num)]; linarith
  -- choosing the singleton `u`
  set Su := (ws L).filter (fun w => M ≤ w ∧ w < 2 * M) with hSu
  have hSuR : (Su.card : ℝ) ≤ A * M := hQc i le_rfl hi
  have hSu32 : Su.card * 32 ≤ M := by
    have h1 : (Su.card : ℝ) * 32 ≤ M := by
      have : A * (M : ℝ) ≤ 1 / 32 * M := mul_le_mul_of_nonneg_right hA1 (by positivity)
      linarith
    exact_mod_cast h1
  obtain ⟨u, hu, huS⟩ := exists_mem_notMem_of_card_lt_card (s := Su) (t := Ico M (12 * N))
    (by rw [Nat.card_Ico]; omega)
  rw [mem_Ico] at hu
  have huL : u ∉ ws L := fun h => huS (mem_filter.2 ⟨h, by omega⟩)
  -- the forbidden set for the core
  set T := ws L ∪ (ss L).image (u + ·) with hT
  set s2 := ((ss L).filter (· < 2 * M)).card with hs2
  set s2' := ((ps Q.reverse).filter (· < 2 * M)).card with hs2'
  have hQge : ∀ q ∈ Q.reverse, X ^ 2 ≤ q := fun q hq => hXX ▸ (hQr q (List.mem_reverse.1 hq)).1
  have hs2'X : s2' * X ^ 2 ≤ 2 * M := ps_filter_card hQge _
  have hs2le : s2 ≤ F.length + s2' := ss_append_filter_card F Q _
  have hFl : F.length < X := lt_of_le_of_lt (length_le_sum hFpos) hFs
  have hT'sub : T ∩ Ico (12 * N) (12 * N + 4 * 2 ^ e) ⊆
      Su ∪ ((ss L).filter (· < 2 * M)).image (u + ·) := by
    intro w hw
    rw [mem_inter, mem_Ico, hT, mem_union] at hw
    obtain ⟨hw | hw, hw1, hw2⟩ := hw
    · exact mem_union_left _ (mem_filter.2 ⟨hw, by omega, by omega⟩)
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
      exact mem_union_right _ (mem_image.2 ⟨s, mem_filter.2 ⟨hs, by omega⟩, rfl⟩)
  set t := (T ∩ Ico (12 * N) (12 * N + 4 * 2 ^ e)).card with ht
  have htle : t ≤ Su.card + s2 := by
    have := card_le_card hT'sub
    have := card_union_le Su (((ss L).filter (· < 2 * M)).image (u + ·))
    have := card_image_le (s := (ss L).filter (· < 2 * M)) (f := (u + ·))
    omega
  have hTN : 2 * t ≤ 2 ^ e := by
    have h1 : s2' * 128 ≤ s2' * X ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    rw [← hNdef]
    omega
  -- the repaired core
  obtain ⟨c, hcr, hcm, -, E, hE, hcs⟩ := repair e (12 * N) T hTN
  rw [← hNdef] at hcr hcm hE hcs
  set coreL := (List.range' 0 N).map c with hcoreL
  set b := u :: coreL with hb
  have hcore_mem : ∀ w ∈ coreL, 12 * N ≤ w ∧ w < 16 * N ∧ w ∉ T := by
    intro w hw
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_coreL.1 hw
    have := hcr ℓ hℓ; exact ⟨this.1, by omega, this.2.2⟩
  have hMb1 : Mb x d (i + 1) = M * 2 ^ d := by
    rw [hMdef, Mb_mul x d i (i + 1) (by omega)]; simp
  have h2d : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hMb1' : 2 * M ≤ Mb x d (i + 1) := by rw [hMb1]; nlinarith
  refine ⟨Q ++ b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- range of the terms
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · have := hQr q hq; exact ⟨this.1, by omega⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨by omega, by omega⟩
      · have := hcore_mem q hq; exact ⟨by omega, by omega⟩
  · -- increasing
    rw [← List.append_assoc, List.pairwise_append]
    refine ⟨hQp, ?_, ?_⟩
    · rw [hb, List.pairwise_cons]
      exact ⟨fun y hy => by have := hcore_mem y hy; omega, pairwise_coreL hcm⟩
    · intro a ha y hy
      have hy' : M ≤ y := by
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := hcore_mem y hy; omega
      rcases List.mem_append.1 ha with ha | ha
      · have := List.le_sum_of_mem ha; omega
      · have := hQr a ha; omega
  · -- admissibility
    rw [← List.append_assoc]
    apply adm_append hQa
    intro m hm
    rcases m with _ | j
    · simpa [hb] using huL
    · have hj : j < N := by simp [hb, hcoreL] at hm; omega
      have hbj : b[j + 1] = c j := by simp [hb, hcoreL]
      have htake : b.take (j + 1) = u :: (List.range' 0 j).map c := by
        rw [hb, List.take_succ_cons, hcoreL, take_coreL c hj.le]
      rw [hbj, htake]
      set P := (List.range' 0 j).map c with hP
      have hPge : ∀ w ∈ P, 12 * N ≤ w := by
        intro w hw
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_coreL.1 hw
        exact (hcr ℓ (by omega)).1
      have hcj := hcr j hj
      intro hmem
      rcases mem_ws_append.1 hmem with h | h | ⟨s, hs, p, hp, hsp⟩
      · exact hcj.2.2 (mem_union_left _ h)
      · rcases mem_ws_cons.1 h with h | h
        · rcases mem_ps_cons.1 h with h | ⟨p, hp, h⟩
          · omega
          · have := ps_ge hPge p hp; omega
        · rcases ws_lo hPge _ h with h | h
          · obtain ⟨ℓ, hℓ, he'⟩ := mem_coreL.1 h
            have := hcm ℓ j hℓ hj; omega
          · omega
      · rcases mem_ps_cons.1 hp with rfl | ⟨p', hp', rfl⟩
        · exact hcj.2.2 (mem_union_right _ (mem_image.2 ⟨s, hs, by omega⟩))
        · have := ps_ge hPge p' hp'; omega
  · -- total
    have hcs_le : coreL.sum ≤ coreL.length • (16 * N) :=
      List.sum_le_card_nsmul _ _ (fun w hw => (hcore_mem w hw).2.1.le)
    have hlen : coreL.length = N := by simp [hcoreL]
    rw [hlen, smul_eq_mul] at hcs_le
    rw [List.sum_append, hb, List.sum_cons, hMb1]
    have hP1 : N ≤ N * N := Nat.le_mul_of_pos_left N (by omega)
    have hP2 : M ^ 2 = 64 * (N * N) := by rw [hMN]; ring
    have hP3 : N * (16 * N) = 16 * (N * N) := by ring
    have hP4 : 16 * M ^ 2 ≤ (M * 2 ^ d) ^ 2 := by
      rw [mul_pow, mul_comm 16]
      apply Nat.mul_le_mul_left
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left h2d 2
    omega
  · -- reciprocal sum, lower bound
    rw [recip_append, hb, recip_cons]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hcb := recip_bounds (l := coreL) (lo := 12 * N) (hi := 16 * N) (by positivity) (by
      intro w hw
      have := hcore_mem w hw
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1.le⟩)
    have hlen : (coreL.length : ℝ) = N := by simp [hcoreL]
    rw [hlen] at hcb
    have : (N : ℝ) * (1 / (16 * N)) = 1 / 16 := by field_simp
    have hu0 : (0 : ℝ) ≤ 1 / (u : ℝ) := by positivity
    push_cast
    linarith [hcb.1]
  · -- reciprocal sum, upper bound
    rw [recip_append, hb, recip_cons]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hcb := recip_bounds (l := coreL) (lo := 12 * N) (hi := 16 * N) (by positivity) (by
      intro w hw
      have := hcore_mem w hw
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1.le⟩)
    have hlen : (coreL.length : ℝ) = N := by simp [hcoreL]
    rw [hlen] at hcb
    have : (N : ℝ) * (1 / (12 * N)) = 1 / 12 := by field_simp
    have hu1 : 1 / (u : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ u by omega))
    push_cast
    linarith [hcb.2]
  · -- counting
    intro i' hi1 hi'k
    rw [← List.append_assoc]
    set M' := Mb x d i' with hM'def
    have hdi : 1 ≤ i' - i := by omega
    have hdd : d ≤ d * (i' - i) := Nat.le_mul_of_pos_right d hdi
    set R := 2 ^ (d * (i' - i)) with hRdef
    have hM'R : M' = M * R := Mb_mul x d i i' (by omega)
    set y := 2 ^ (d * (i' - i) - 1) with hydef
    have hRy : R = 2 * y := by
      rw [hRdef, hydef, ← pow_succ']; congr 1; omega
    have hM'X3 : M' ≤ X ^ 3 := by
      rw [hXdef, ← pow_mul, mul_comm x 3]; exact Mb_le hdk hi'k.le
    have hRk : R ≤ 2 ^ (d * k) := Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ (by omega))
    -- decomposition of the new window sums
    set W1 := (ws L).filter (fun w => M' ≤ w ∧ w < 2 * M') with hW1
    set W2 := (ps b).filter (· < 2 * M') with hW2
    set W3 := (ws coreL).filter (fun w => M' ≤ w ∧ w < 2 * M') with hW3
    set S3 := (ss L).filter (· < 2 * M') with hS3
    set W4 := image₂ (· + ·) S3 W2 with hW4
    have hWsub : (ws (L ++ b)).filter (fun w => M' ≤ w ∧ w < 2 * M') ⊆ W1 ∪ W2 ∪ W3 ∪ W4 := by
      intro w hw
      rw [mem_filter] at hw
      obtain ⟨hw, h1, h2⟩ := hw
      rcases mem_ws_append.1 hw with h | h | ⟨s, hs, p, hp, rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h, h1, h2⟩)))
      · rw [hb] at h
        rcases mem_ws_cons.1 h with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h, h2⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h, h1, h2⟩))
      · exact mem_union_right _ (mem_image₂.2 ⟨s, mem_filter.2 ⟨hs, by omega⟩, p,
          mem_filter.2 ⟨hp, by omega⟩, rfl⟩)
    have hWcard : ((ws (L ++ b)).filter (fun w => M' ≤ w ∧ w < 2 * M')).card ≤
        W1.card + W2.card + W3.card + W4.card := by
      have := card_le_card hWsub
      have := card_union_le (W1 ∪ W2 ∪ W3) W4
      have := card_union_le (W1 ∪ W2) W3
      have := card_union_le W1 W2
      omega
    -- the four pieces
    have hw1 : (W1.card : ℝ) ≤ A * M' := hQc i' (by omega) hi'k
    have hbge : ∀ q ∈ b, X ^ 2 ≤ q := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := hcore_mem q hq; omega
    have hw2 : W2.card * X ^ 2 ≤ 2 * M' := ps_filter_card hbge _
    have ha0 : 0 < 12 * N := by omega
    have hρ : 2 * M' ≤ 2 * R * (12 * N) := by
      rw [hM'R, hMN]
      have : 2 * (8 * N * R) = 16 * (N * R) := by ring
      have : 2 * R * (12 * N) = 24 * (N * R) := by ring
      omega
    have hρy : 2 * R ≤ 8 * y := by omega
    have hyM : y * (12 * N + 4 * N) ≤ M' := by
      rw [hM'R, hMN, hRy]
      have : y * (12 * N + 4 * N) = 16 * (N * y) := by ring
      have : 8 * N * (2 * y) = 16 * (N * y) := by ring
      omega
    have hw3 := core_count c (12 * N) N E hcs (fun ℓ hℓ => (hcr ℓ hℓ).1) M' y (2 * R)
      ha0 hρ hρy hyM
    have hw4 : W4.card ≤ S3.card * W2.card := card_image₂_le _ _ _
    set s3' := ((ps Q.reverse).filter (· < 2 * M')).card with hs3'
    have hS3 : S3.card ≤ F.length + s3' := ss_append_filter_card F Q _
    have hs3'X : s3' * X ^ 2 ≤ 2 * M' := ps_filter_card hQge _
    -- Ford's estimate
    have hyd : 2 ^ (d - 1) ≤ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hy2 : y ^ 2 ≤ 2 * M' := by
      have h1 : y ≤ R := by omega
      have h2 : R ^ 2 ≤ 2 ^ x := by
        rw [hRdef, ← pow_mul]; apply Nat.pow_le_pow_right (by norm_num)
        have h5 := Nat.mul_le_mul_left d (show i' - i ≤ k by omega)
        have h6 : d * (i' - i) * 2 = 2 * (d * (i' - i)) := by ring
        have h7 : 2 * d * k = 2 * (d * k) := by ring
        omega
      have h3 : 2 ^ x ≤ M' := by
        have := Mb_ge x d i'
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) this
      have h4 := Nat.pow_le_pow_left h1 2
      omega
    have hford := H.hFord y (2 * M') (le_trans H.hy0 hyd) hy2
    set φ := 2 * C / (((d : ℝ) - 1) * Real.log 2) ^ δ with hφ
    have hlogy : ((d : ℝ) - 1) * Real.log 2 ≤ Real.log y := by
      rw [hydef, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      have : d - 1 ≤ d * (i' - i) - 1 := by omega
      have h' : ((d - 1 : ℕ) : ℝ) ≤ ((d * (i' - i) - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
      exact h'
    have hden : 0 < (((d : ℝ) - 1) * Real.log 2) ^ δ := Real.rpow_pos_of_pos hdpos _
    have hford' : (((Icc 1 (2 * M')).filter (HasDivIn y)).card : ℝ) ≤ φ * M' := by
      refine hford.trans ?_
      have hle : (((d : ℝ) - 1) * Real.log 2) ^ δ ≤ Real.log y ^ δ :=
        Real.rpow_le_rpow hdpos.le hlogy H.hδ
      calc C * ((2 * M' : ℕ) : ℝ) / Real.log y ^ δ
          ≤ C * ((2 * M' : ℕ) : ℝ) / (((d : ℝ) - 1) * Real.log 2) ^ δ :=
            div_le_div_of_nonneg_left (by have := H.hC; positivity) hden hle
        _ = φ * M' := by rw [hφ]; push_cast; ring
    -- combine
    have hFlR : (F.length : ℝ) ≤ X := by exact_mod_cast hFl.le
    have hw4R : (W4.card : ℝ) ≤ (S3.card : ℝ) * (W2.card : ℝ) := cR_le_mul hw4
    have hs3'XR : (s3' : ℝ) * (X : ℝ) ^ 2 ≤ 2 * (M' : ℝ) := cR_mul_sq_le hs3'X
    have hs2'XR : (s2' : ℝ) * (X : ℝ) ^ 2 ≤ 2 * (M : ℝ) := cR_mul_sq_le hs2'X
    have hs2R : (s2 : ℝ) ≤ X + s2' := by
      have h1 : (s2 : ℝ) ≤ F.length + s2' := cR_le_add hs2le
      exact h1.trans (add_le_add hFlR le_rfl)
    have hS3R : (S3.card : ℝ) ≤ X + s3' := by
      have h1 : (S3.card : ℝ) ≤ F.length + s3' := cR_le_add hS3
      exact h1.trans (add_le_add hFlR le_rfl)
    have hcomb := combine (X := (X : ℝ)) (M := (M : ℝ)) (M' := (M' : ℝ)) (R := (R : ℝ))
      (A := A) (φ := φ)
      (W := (((ws (L ++ b)).filter (fun w => M' ≤ w ∧ w < 2 * M')).card : ℝ))
      (w1 := W1.card) (w2 := W2.card) (w3 := W3.card) (w4 := W4.card) (e := E.card) (t := t)
      (s1 := Su.card) (s2 := s2) (s2' := s2') (s3 := S3.card) (s3' := s3')
      (by have := Nat.cast_le (α := ℝ) |>.mpr hX128; rwa [Nat.cast_ofNat] at this)
      (cR_sq_le hXM) (cR_cube_le hM'X3)
      (by rw [hM'R, Nat.cast_mul, mul_comm]) (Nat.cast_nonneg _) (cR_le_add4 hWcard) hw1
      (Nat.cast_nonneg _) (cR_mul_sq_le hw2)
      (by
        have h3 : (W3.card : ℝ) ≤
            ((Icc 1 (2 * M')).filter (HasDivIn y)).card + 2 * (2 * R * E.card) :=
          cR_le_add_mul hw3
        refine h3.trans ?_
        rw [show (2 : ℝ) * (2 * R * E.card) = 4 * R * E.card by ring]
        exact add_le_add hford' le_rfl)
      (cR_le_cmul 4 hE) (cR_le_add htle) hSuR
      hs2R
      hs2'XR hw4R hS3R hs3'XR
    refine hcomb.trans (le_of_eq ?_)
    have hcX : c0 = φ + 64 / (X : ℝ) := by rw [hc0, cst, hφ, hXdef]; push_cast; ring
    rw [hA, ← hcX]
    ring

lemma block_loop {C δ : ℝ} {y₀ x d k : ℕ} (H : StageHyp C δ y₀ x d k)
    {F : List ℕ} (hFp : F.Pairwise (· < ·)) (hFa : Adm F) (hFs : F.sum < 2 ^ x)
    (hFpos : ∀ f ∈ F, 0 < f) : ∀ i ≤ k, ∃ Q, BInv C δ x d k F i Q := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨[], by simp, by simpa using hFp, by simpa using hFa, by simp, by simp [recip],
      by simp [recip], ?_⟩
    intro i' _ _
    have : (ws (F ++ [])).filter (fun w => Mb x d i' ≤ w ∧ w < 2 * Mb x d i') = ∅ := by
      apply filter_eq_empty_iff.2
      intro w hw
      have h1 := ws_le_sum w (by simpa using hw)
      have h2 := Mb_ge x d i'
      have h3 : 2 ^ x ≤ 2 ^ (2 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [this]; simp
  | succ i ih =>
    intro hi
    obtain ⟨Q, hQ⟩ := ih (by omega)
    exact block_step H hFs hFpos (by omega) hQ

/-- One stage: from an admissible list of total below `X = 2^x`, append `k` dense intervals. -/
lemma stage {C δ : ℝ} {y₀ x d k : ℕ} (H : StageHyp C δ y₀ x d k)
    {F : List ℕ} (hFp : F.Pairwise (· < ·)) (hFa : Adm F) (hFs : F.sum < 2 ^ x)
    (hFpos : ∀ f ∈ F, 0 < f) :
    ∃ G, (F ++ G).Pairwise (· < ·) ∧ Adm (F ++ G) ∧ (∀ g ∈ G, 2 ^ x ≤ g ∧ g < 2 ^ (5 * x)) ∧
      (F ++ G).sum < 2 ^ (5 * x) ∧ (k : ℝ) / 16 ≤ recip G ∧ recip G ≤ k := by
  obtain ⟨Q, hQr, hQp, hQa, hQs, hQr1, hQr2, -⟩ := block_loop H hFp hFa hFs hFpos k le_rfl
  have hx := H.hx
  have hdk := H.hdk
  have hMk := Mb_le (k := k) hdk le_rfl
  have h3 : 2 ^ (3 * x) ≤ 2 ^ (5 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨Q, hQp, hQa, fun g hg => ?_, ?_, hQr1, hQr2⟩
  · have := hQr g hg
    have h1 : 2 ^ x ≤ 2 ^ (2 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [List.sum_append]
    have hsq : Mb x d k ^ 2 ≤ 2 ^ (5 * x - 1) := by
      unfold Mb; rw [← pow_mul]; apply Nat.pow_le_pow_right (by norm_num)
      have : d * k * 2 = 2 * d * k := by ring
      omega
    have h4 : 2 ^ x < 2 ^ (5 * x - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (5 * x) = 2 * 2 ^ (5 * x - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-! ## Choice of parameters -/

lemma ev_hdk : ∀ᶠ t : ℕ in Filter.atTop, 2 * 4 ^ t * t + 1 ≤ 5 ^ t := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (4 : ℝ) / 5)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have h2 := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with t ht ht1
  simp only [pow_one] at ht
  have h5 : (5 : ℝ) ≤ 5 ^ t := by
    calc (5 : ℝ) = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ t := pow_le_pow_right₀ (by norm_num) ht1
  have h45 : ((4 : ℝ) / 5) ^ t * 5 ^ t = 4 ^ t := by rw [← mul_pow]; norm_num
  have hkey : (t : ℝ) * 4 ^ t ≤ 5 ^ t / 4 := by
    have := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ 5 ^ t by positivity)
    rw [mul_assoc, h45] at this; linarith
  have : (2 * 4 ^ t * t + 1 : ℝ) ≤ 5 ^ t := by nlinarith
  exact_mod_cast this

lemma ev_hy0 (y₀ : ℕ) : ∀ᶠ t : ℕ in Filter.atTop, y₀ ≤ 2 ^ (4 ^ t - 1) := by
  filter_upwards [Filter.eventually_ge_atTop y₀] with t ht
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 : t < 4 ^ t := Nat.lt_pow_self (by norm_num)
  have h3 : 2 ^ t ≤ 2 ^ (4 ^ t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma ev_hc {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) {K : ℕ} (hK : 17 ≤ ((2 : ℝ) ^ δ) ^ K) :
    ∀ᶠ t : ℕ in Filter.atTop, cst C δ (5 ^ t) (4 ^ t) * 17 ^ (t / K) ≤ 1 / 2 := by
  set q := (2 : ℝ) ^ δ with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) hδ
  have hq0 : 0 < q := by linarith
  set b := (Real.log 2 / 2) ^ δ with hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  -- 17^(t/K) ≤ q^t
  have h17 : ∀ t : ℕ, (17 : ℝ) ^ (t / K) ≤ q ^ t := by
    intro t
    calc (17 : ℝ) ^ (t / K) ≤ (q ^ K) ^ (t / K) := pow_le_pow_left₀ (by norm_num) hK _
      _ = q ^ (K * (t / K)) := by rw [pow_mul]
      _ ≤ q ^ t := pow_le_pow_right₀ hq1.le (Nat.mul_div_le t K)
  -- the denominator
  have hden : ∀ t : ℕ, 1 ≤ t → q ^ (2 * t) * b ≤ ((((4 ^ t : ℕ) : ℝ) - 1) * Real.log 2) ^ δ := by
    intro t ht
    have h4 : (2 : ℝ) ≤ 4 ^ t := by
      calc (2 : ℝ) ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ t := pow_le_pow_right₀ (by norm_num) ht
    have hle : (4 : ℝ) ^ t * (Real.log 2 / 2) ≤ (((4 ^ t : ℕ) : ℝ) - 1) * Real.log 2 := by
      push_cast; nlinarith
    have heq : ((4 : ℝ) ^ t * (Real.log 2 / 2)) ^ δ = q ^ (2 * t) * b := by
      rw [Real.mul_rpow (by positivity) (by positivity), hb, hq]
      congr 1
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [← heq]
    exact Real.rpow_le_rpow (by positivity) hle hδ.le
  -- the two terms tend to zero
  have hT1 : Filter.Tendsto (fun t : ℕ => (2 * C / b) * (q⁻¹) ^ t) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hq0.le) (inv_lt_one_of_one_lt₀ hq1)
    simpa using this.const_mul (2 * C / b)
  have e1 := hT1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have hlin : ∀ᶠ t : ℕ in Filter.atTop, 5 * t + 8 ≤ 5 ^ t := by
    filter_upwards [ev_hdk, Filter.eventually_ge_atTop 3] with t ht ht2
    have : 4 ≤ 4 ^ t := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 4 * t ≤ 4 ^ t * t := Nat.mul_le_mul_right _ this
    have h3 : 2 * 4 ^ t * t = 2 * (4 ^ t * t) := by ring
    omega
  filter_upwards [e1, hlin, Filter.eventually_ge_atTop 1] with t ht1 ht2 ht3
  unfold cst
  have hD := hden t ht3
  have hDpos : 0 < ((((4 ^ t : ℕ) : ℝ) - 1) * Real.log 2) ^ δ :=
    lt_of_lt_of_le (by positivity) hD
  have hA : 2 * C / ((((4 ^ t : ℕ) : ℝ) - 1) * Real.log 2) ^ δ * 17 ^ (t / K) ≤ 1 / 4 := by
    calc 2 * C / ((((4 ^ t : ℕ) : ℝ) - 1) * Real.log 2) ^ δ * 17 ^ (t / K)
        ≤ 2 * C / (q ^ (2 * t) * b) * q ^ t := by
          apply mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hD) (h17 t)
            (by positivity) (by positivity)
      _ = (2 * C / b) * (q⁻¹) ^ t := by
          rw [inv_pow, pow_mul]; field_simp; ring
      _ ≤ 1 / 4 := ht1
  have hB : 64 / (2 : ℝ) ^ (5 ^ t) * 17 ^ (t / K) ≤ 1 / 4 := by
    have h1 : (17 : ℝ) ^ (t / K) ≤ 2 ^ (5 * t) := by
      calc (17 : ℝ) ^ (t / K) ≤ 17 ^ t := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
        _ ≤ 32 ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = 2 ^ (5 * t) := by rw [pow_mul]; norm_num
    have h2 : (2 : ℝ) ^ (5 * t + 8) ≤ 2 ^ (5 ^ t) := pow_le_pow_right₀ (by norm_num) ht2
    have h3 : (2 : ℝ) ^ (5 * t + 8) = 2 ^ (5 * t) * 256 := by rw [pow_add]; norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  push_cast at hA ⊢
  linarith

/-! ## Assembling the stages into one infinite sequence -/

/-- Properties of the stage-by-stage construction: `L n` is the list after `n` stages, and
stage `n` (with parameter `t₀ + n`) appends `G n`. -/
structure Chain (t₀ K : ℕ) (L G : ℕ → List ℕ) : Prop where
  hK : 1 ≤ K
  ht0 : K ≤ t₀
  h0 : L 0 = []
  hs : ∀ n, L (n + 1) = L n ++ G n
  hp : ∀ n, (L n).Pairwise (· < ·)
  ha : ∀ n, Adm (L n)
  hpos : ∀ n, ∀ f ∈ L n, 0 < f
  hsum : ∀ n, (L n).sum < 2 ^ (5 ^ (t₀ + n))
  hG : ∀ n, ∀ g ∈ G n, 2 ^ (5 ^ (t₀ + n)) ≤ g ∧ g < 2 ^ (5 ^ (t₀ + n + 1))
  hr1 : ∀ n, (((t₀ + n) / K : ℕ) : ℝ) / 16 ≤ recip (G n)
  hr2 : ∀ n, recip (G n) ≤ (((t₀ + n) / K : ℕ) : ℝ)

/-- The infinite sequence determined by a chain of lists. -/
def seqOf (L : ℕ → List ℕ) (i : ℕ) : ℕ := (L (i + 1)).getD i 0

/-- Sum of `1/a` over the elements `a < x` of a set `A` of natural numbers. -/
noncomputable def recipSum (A : Set ℕ) (x : ℝ) : ℝ := by
  classical exact ∑ m ∈ (Finset.range ⌈x⌉₊).filter (· ∈ A), (1 : ℝ) / m

section Chain
variable {t₀ K : ℕ} {L G : ℕ → List ℕ}

lemma Chain.prefix (hc : Chain t₀ K L G) {n m : ℕ} (h : n ≤ m) : L n <+: L m := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact List.prefix_refl _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact List.prefix_refl _
    · rw [hc.hs m]; exact (ih (by omega)).trans (List.prefix_append _ _)

lemma Chain.G_ne (hc : Chain t₀ K L G) (n : ℕ) : G n ≠ [] := by
  intro h
  have h1 := hc.hr1 n
  have h0 : recip ([] : List ℕ) = 0 := by simp [recip]
  rw [h, h0] at h1
  have : 1 ≤ (t₀ + n) / K := (Nat.one_le_div_iff (by have := hc.hK; omega)).2
    (by have := hc.ht0; omega)
  have : (1 : ℝ) ≤ (((t₀ + n) / K : ℕ) : ℝ) := by exact_mod_cast this
  linarith

lemma Chain.length_ge (hc : Chain t₀ K L G) (n : ℕ) : n ≤ (L n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hc.hs n, List.length_append]
    have := List.length_pos_iff.2 (hc.G_ne n)
    omega

lemma Chain.getElem_eq (hc : Chain t₀ K L G) {n i : ℕ} (hi : i < (L n).length) :
    (L n)[i] = seqOf L i := by
  have h1 : i < (L (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hc.length_ge _)
  unfold seqOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  rcases le_total n (i + 1) with h | h
  · exact (hc.prefix h).getElem hi
  · exact ((hc.prefix h).getElem h1).symm

lemma Chain.seq_mem (hc : Chain t₀ K L G) (i : ℕ) : seqOf L i ∈ L (i + 1) := by
  have h1 : i < (L (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hc.length_ge _)
  rw [← hc.getElem_eq h1]; exact List.getElem_mem h1

lemma Chain.strictMono (hc : Chain t₀ K L G) : StrictMono (seqOf L) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h1 : i + 1 < (L (i + 2)).length := lt_of_lt_of_le (Nat.lt_succ_self _) (hc.length_ge _)
  rw [← hc.getElem_eq h1, ← hc.getElem_eq (show i < (L (i + 2)).length by omega)]
  exact List.pairwise_iff_getElem.1 (hc.hp (i + 2)) _ _ _ _ (Nat.lt_succ_self i)

lemma Chain.pos (hc : Chain t₀ K L G) (i : ℕ) : 0 < seqOf L i := hc.hpos _ _ (hc.seq_mem i)

lemma Chain.take_eq (hc : Chain t₀ K L G) {n m : ℕ} (h : m ≤ (L n).length) :
    (L n).take m = (List.range' 0 m).map (seqOf L) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range']
    rw [hc.getElem_eq]; simp

lemma Chain.adm (hc : Chain t₀ K L G) (m s e : ℕ) (hse : s + 2 ≤ e) :
    seqOf L m ≠ ∑ i ∈ Ico s e, seqOf L i := by
  by_cases hem : e ≤ m
  · have hm : m < (L (m + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self m) (hc.length_ge _)
    have hA := hc.ha (m + 1) m hm
    rw [hc.getElem_eq hm, hc.take_eq hm.le] at hA
    intro heq
    apply hA
    rw [mem_ws_range']
    exact ⟨s, e, by omega, by omega, by omega, heq⟩
  · have hmono := hc.strictMono
    have h1 : seqOf L m ≤ seqOf L (e - 1) := hmono.monotone (by omega)
    have h2 : seqOf L s + seqOf L (e - 1) ≤ ∑ i ∈ Ico s e, seqOf L i := by
      rw [show e = (e - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have : seqOf L s ≤ ∑ i ∈ Ico s (e - 1), seqOf L i :=
        Finset.single_le_sum (f := seqOf L) (fun _ _ => Nat.zero_le _)
          (mem_Ico.2 ⟨le_rfl, by omega⟩)
      simp only [Nat.add_sub_cancel]
      omega
    have h3 := hc.pos s
    omega

lemma Chain.mem_range (hc : Chain t₀ K L G) {m : ℕ} :
    m ∈ Set.range (seqOf L) ↔ ∃ n, m ∈ L n := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + 1, hc.seq_mem i⟩
  · rintro ⟨n, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
    exact ⟨i, (hc.getElem_eq hi).symm⟩

lemma Chain.recip_L (hc : Chain t₀ K L G) (n : ℕ) :
    recip (L n) = ∑ j ∈ range n, recip (G j) := by
  induction n with
  | zero => simp [hc.h0, recip]
  | succ n ih => rw [hc.hs n, recip_append, ih, sum_range_succ]

lemma Chain.lt_of_mem (hc : Chain t₀ K L G) {n f : ℕ} (hf : f ∈ L n) :
    f < 2 ^ (5 ^ (t₀ + n)) :=
  lt_of_le_of_lt (List.le_sum_of_mem hf) (hc.hsum n)

lemma Chain.mem_of_lt (hc : Chain t₀ K L G) {n m : ℕ} (hm : m < 2 ^ (5 ^ (t₀ + n + 1))) :
    ∀ n', m ∈ L n' → m ∈ L (n + 1) := by
  intro n' hn'
  induction n' with
  | zero => rw [hc.h0] at hn'; simp at hn'
  | succ j ih =>
    by_cases h : j + 1 ≤ n + 1
    · exact (hc.prefix h).subset hn'
    · rw [hc.hs j] at hn'
      rcases List.mem_append.1 hn' with h1 | h1
      · exact ih h1
      · have := (hc.hG j m h1).1
        have : 2 ^ (5 ^ (t₀ + n + 1)) ≤ 2 ^ (5 ^ (t₀ + j)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega

lemma Chain.recipSum_bounds (hc : Chain t₀ K L G) (n : ℕ) (x : ℝ)
    (hx1 : ((2 ^ (5 ^ (t₀ + n)) : ℕ) : ℝ) ≤ x) (hx2 : x < ((2 ^ (5 ^ (t₀ + n + 1)) : ℕ) : ℝ)) :
    recip (L n) ≤ recipSum (Set.range (seqOf L)) x ∧
      recipSum (Set.range (seqOf L)) x ≤ recip (L (n + 1)) := by
  classical
  have hrec : ∀ n, recip (L n) = ∑ m ∈ (L n).toFinset, (1 : ℝ) / m := fun n => by
    rw [List.sum_toFinset _ (hc.hp n).nodup]; rfl
  unfold recipSum
  constructor
  · rw [hrec]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [List.mem_toFinset] at hm
      rw [mem_filter, Finset.mem_range, Nat.lt_ceil]
      refine ⟨?_, hc.mem_range.2 ⟨n, hm⟩⟩
      have := hc.lt_of_mem hm
      have : (m : ℝ) < ((2 ^ (5 ^ (t₀ + n)) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · intro i _ _; positivity
  · rw [hrec]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [mem_filter, Finset.mem_range, Nat.lt_ceil] at hm
      obtain ⟨n', hn'⟩ := hc.mem_range.1 hm.2
      rw [List.mem_toFinset]
      apply hc.mem_of_lt _ n' hn'
      have : (m : ℝ) < ((2 ^ (5 ^ (t₀ + n + 1)) : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · intro i _ _; positivity

end Chain

/-! ## The chain exists under the Ford hypothesis -/

/-- The weakened form (1) of Ford's divisor estimate, with some exponent `δ > 0`:
for some constants `C` and `y₀`, whenever `y₀ ≤ y` and `y² ≤ Z`, at most `C Z (log y)^(-δ)`
integers `m ∈ [1, Z]` have a divisor `r` with `y < r ≤ 8 y`. Ford (2008, Corollary 2, with
`δ = 1 - (1 + log log 2)/log 2`) proves this, but it is not in Mathlib and enters here as a
hypothesis. -/
def FordHypothesis : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ y₀ : ℕ, FordBound C δ y₀

/-- Iterating a stage map `g`, starting with stage parameter `t₀`. -/
def iterL (g : ℕ → List ℕ → List ℕ) (t₀ : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => iterL g t₀ n ++ g (t₀ + n) (iterL g t₀ n)

lemma exists_chain (hF : FordHypothesis) : ∃ t₀ K : ℕ, ∃ L G : ℕ → List ℕ, Chain t₀ K L G := by
  obtain ⟨δ, hδ, C, y₀, hFord⟩ := hF
  set C' := max C 0 with hC'
  have hFord' : FordBound C' δ y₀ := by
    intro y Z hy hZ
    refine (hFord y Z hy hZ).trans ?_
    have : 0 ≤ (Z : ℝ) / Real.log y ^ δ :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg y) _)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 17 < ((2 : ℝ) ^ δ) ^ K :=
    pow_unbounded_of_one_lt 17 (Real.one_lt_rpow (by norm_num) hδ)
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · norm_num at hK
    · exact h
  have hev := ((ev_hdk.and (ev_hy0 y₀)).and (ev_hc (le_max_right C 0) hδ hK.le)).and
    (Filter.eventually_ge_atTop (K + 2))
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 hev
  have hSH : ∀ t, t₀ ≤ t → StageHyp C' δ y₀ (5 ^ t) (4 ^ t) (t / K) := by
    intro t ht
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht₀ t ht
    have h4t : 4 ≤ 4 ^ t := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5t : 25 ≤ 5 ^ t := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨le_max_right _ _, hδ.le, by omega, by omega, ?_, h2, h3, hFord'⟩
    have : 4 ^ t * (t / K) ≤ 4 ^ t * t := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    have e1 : 2 * 4 ^ t * (t / K) = 2 * (4 ^ t * (t / K)) := by ring
    have e2 : 2 * 4 ^ t * t = 2 * (4 ^ t * t) := by ring
    omega
  have hstage : ∀ t F, t₀ ≤ t → F.Pairwise (· < ·) → Adm F → F.sum < 2 ^ (5 ^ t) →
      (∀ f ∈ F, 0 < f) → ∃ G, (F ++ G).Pairwise (· < ·) ∧ Adm (F ++ G) ∧
        (∀ g ∈ G, 2 ^ (5 ^ t) ≤ g ∧ g < 2 ^ (5 ^ (t + 1))) ∧
        (F ++ G).sum < 2 ^ (5 ^ (t + 1)) ∧
        ((t / K : ℕ) : ℝ) / 16 ≤ recip G ∧ recip G ≤ ((t / K : ℕ) : ℝ) := by
    intro t F ht h1 h2 h3 h4
    obtain ⟨G, g1, g2, g3, g4, g5, g6⟩ := stage (hSH t ht) h1 h2 h3 h4
    have e : 5 * 5 ^ t = 5 ^ (t + 1) := by rw [pow_succ]; ring
    rw [e] at g3 g4
    exact ⟨G, g1, g2, g3, g4, g5, g6⟩
  choose! g hg using hstage
  set L := iterL g t₀ with hL
  have hinv : ∀ n, (L n).Pairwise (· < ·) ∧ Adm (L n) ∧ (L n).sum < 2 ^ (5 ^ (t₀ + n)) ∧
      ∀ f ∈ L n, 0 < f := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [hL, iterL], by simpa [hL, iterL] using adm_nil, ?_, by simp [hL, iterL]⟩
      simp only [hL, iterL, List.sum_nil]; positivity
    | succ n ih =>
      obtain ⟨g1, g2, g3, g4, -, -⟩ := hg (t₀ + n) (L n) (by omega) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      have e : t₀ + n + 1 = t₀ + (n + 1) := by omega
      rw [e] at g4
      refine ⟨g1, g2, g4, ?_⟩
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact ih.2.2.2 f hf
      · have := (g3 f hf).1; have : 0 < 2 ^ (5 ^ (t₀ + n)) := by positivity
        omega
  refine ⟨t₀, K, L, fun n => g (t₀ + n) (L n), ⟨hK1, by have := (ht₀ t₀ le_rfl).2; omega, rfl,
    fun n => rfl, fun n => (hinv n).1, fun n => (hinv n).2.1, fun n => (hinv n).2.2.2,
    fun n => (hinv n).2.2.1, ?_, ?_, ?_⟩⟩
  · intro n
    have := (hg (t₀ + n) (L n) (by omega) (hinv n).1 (hinv n).2.1 (hinv n).2.2.1
      (hinv n).2.2.2).2.2.1
    simpa [Nat.add_assoc] using this
  · intro n
    exact (hg (t₀ + n) (L n) (by omega) (hinv n).1 (hinv n).2.1 (hinv n).2.2.1
      (hinv n).2.2.2).2.2.2.2.1
  · intro n
    exact (hg (t₀ + n) (L n) (by omega) (hinv n).1 (hinv n).2.1 (hinv n).2.2.1
      (hinv n).2.2.2).2.2.2.2.2

/-! ## Growth of the reciprocal sum -/

lemma loglog_bounds (T : ℕ) (hT : 5 ≤ T) (x : ℝ) (hx1 : ((2 ^ (5 ^ T) : ℕ) : ℝ) ≤ x)
    (hx2 : x < ((2 ^ (5 ^ (T + 1)) : ℕ) : ℝ)) :
    (T : ℝ) / 2 ≤ Real.log (Real.log x) ∧ Real.log (Real.log x) ≤ 5 * T := by
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num); norm_num at this; linarith
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have := Real.one_sub_inv_le_log_of_pos (x := Real.log 2) (by linarith)
    have : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hll2' : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (by linarith) hlog2'
  have hl5 : 4 / 5 ≤ Real.log 5 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 5) (by norm_num); norm_num at this; linarith
  have hl5' : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (x := 5) (by norm_num); linarith
  have hTr : (5 : ℝ) ≤ T := by exact_mod_cast hT
  -- logarithms of the endpoints
  have hend : ∀ m : ℕ, Real.log (Real.log ((2 ^ (5 ^ m) : ℕ) : ℝ)) = m * Real.log 5 +
      Real.log (Real.log 2) := by
    intro m
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_mul (by positivity) (by linarith),
      Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hpos : ∀ m : ℕ, 0 < Real.log ((2 ^ (5 ^ m) : ℕ) : ℝ) := by
    intro m
    apply Real.log_pos
    have : 1 < 2 ^ (5 ^ m) := Nat.one_lt_two_pow (by positivity)
    exact_mod_cast this
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hlx1 : Real.log ((2 ^ (5 ^ T) : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hx1
  have hlx2 : Real.log x ≤ Real.log ((2 ^ (5 ^ (T + 1)) : ℕ) : ℝ) :=
    Real.log_le_log hxpos hx2.le
  have h1 := Real.log_le_log (hpos T) hlx1
  have h2 := Real.log_le_log (lt_of_lt_of_le (hpos T) hlx1) hlx2
  rw [hend] at h1 h2
  push_cast at h2
  constructor
  · nlinarith
  · nlinarith

lemma sum_range_add_one (n : ℕ) : ∑ j ∈ range n, ((j : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Main theorem** (conditional on the weakened Ford estimate `FordHypothesis`).
There is a strictly increasing sequence `a` of positive integers such that no term is the
sum of two or more consecutive terms, and whose reciprocal sum below `x` is of exact order
`(log log x)^2` for all sufficiently large real `x`. -/
theorem erdos_consecutive_reciprocal_growth (hF : FordHypothesis) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
        c₁ * Real.log (Real.log x) ^ 2 ≤ recipSum (Set.range a) x ∧
        recipSum (Set.range a) x ≤ c₂ * Real.log (Real.log x) ^ 2 := by
  obtain ⟨t₀, K, L, G, hc⟩ := exists_chain hF
  have hK := hc.hK
  have ht0 := hc.ht0
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨seqOf L, hc.strictMono, hc.pos, hc.adm, 1 / (3200 * K), 8,
    ((2 ^ (5 ^ (t₀ + (t₀ + 5))) : ℕ) : ℝ), by positivity, by norm_num, ?_⟩
  intro x hx
  have Xmono : ∀ m m' : ℕ, m ≤ m' → ((2 ^ (5 ^ m) : ℕ) : ℝ) ≤ ((2 ^ (5 ^ m') : ℕ) : ℝ) := by
    intro m m' h
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  have hex : ∃ n, x < ((2 ^ (5 ^ (t₀ + n + 1)) : ℕ) : ℝ) := by
    refine ⟨⌈x⌉₊, ?_⟩
    have h1 : t₀ + ⌈x⌉₊ + 1 < 2 ^ (t₀ + ⌈x⌉₊ + 1) := Nat.lt_two_pow_self
    have h2 : t₀ + ⌈x⌉₊ + 1 < 5 ^ (t₀ + ⌈x⌉₊ + 1) := Nat.lt_pow_self (by norm_num)
    have h3 : 2 ^ (t₀ + ⌈x⌉₊ + 1) ≤ 2 ^ (5 ^ (t₀ + ⌈x⌉₊ + 1)) :=
      Nat.pow_le_pow_right (by norm_num) h2.le
    have h4 : (⌈x⌉₊ : ℝ) < ((2 ^ (5 ^ (t₀ + ⌈x⌉₊ + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈x⌉₊ < 2 ^ (5 ^ (t₀ + ⌈x⌉₊ + 1)) by omega)
    exact lt_of_le_of_lt (Nat.le_ceil x) h4
  classical
  set n := Nat.find hex with hn
  have hn2 : x < ((2 ^ (5 ^ (t₀ + n + 1)) : ℕ) : ℝ) := Nat.find_spec hex
  have hn1 : t₀ + 5 ≤ n := by
    by_contra h
    have := Xmono (t₀ + n + 1) (t₀ + (t₀ + 5)) (by omega)
    linarith
  have hx1 : ((2 ^ (5 ^ (t₀ + n)) : ℕ) : ℝ) ≤ x := by
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have := Nat.find_min hex (show n' < n by omega)
    rw [not_lt] at this
    rw [hn', show t₀ + (n' + 1) = t₀ + n' + 1 by omega]
    exact this
  obtain ⟨hlow, hup⟩ := hc.recipSum_bounds n x hx1 hn2
  obtain ⟨hll1, hll2⟩ := loglog_bounds (t₀ + n) (by omega) x hx1 (by simpa using hn2)
  set T : ℝ := ((t₀ + n : ℕ) : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hnT : T ≤ 2 * n := by
    rw [hT]; push_cast
    have : (t₀ : ℝ) ≤ n := by exact_mod_cast (by omega : t₀ ≤ n)
    linarith
  constructor
  · -- lower bound
    refine le_trans ?_ hlow
    rw [hc.recip_L]
    have hterm : ∀ j ∈ range n, ((j : ℝ) + 1) / (16 * K) ≤ recip (G j) := by
      intro j _
      refine le_trans ?_ (hc.hr1 j)
      have hq : j + 1 ≤ K * ((t₀ + j) / K) := by
        have := Nat.div_add_mod (t₀ + j) K
        have := Nat.mod_lt (t₀ + j) (show 0 < K by omega)
        omega
      have hq' : ((j : ℝ) + 1) ≤ K * (((t₀ + j) / K : ℕ) : ℝ) := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_div, sum_range_add_one] at hsum
    refine le_trans ?_ hsum
    have hsq : Real.log (Real.log x) ^ 2 ≤ (5 * T) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hll2 2
    have hnr : (0 : ℝ) ≤ n := by positivity
    calc 1 / (3200 * K) * Real.log (Real.log x) ^ 2 ≤ 1 / (3200 * K) * (5 * T) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ n * (n + 1) / 2 / (16 * K) := by
          rw [div_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (5 * T) ^ 2 ≤ 100 * (n : ℝ) ^ 2 := by nlinarith
          have h2 : (n : ℝ) ^ 2 ≤ n * (n + 1) := by nlinarith
          nlinarith
  · -- upper bound
    refine le_trans hup ?_
    rw [hc.recip_L]
    have hterm : ∀ j ∈ range (n + 1), recip (G j) ≤ T := by
      intro j hj
      refine le_trans (hc.hr2 j) ?_
      rw [hT]
      have : (t₀ + j) / K ≤ t₀ + n := le_trans (Nat.div_le_self _ _) (by
        have := mem_range.1 hj; omega)
      exact_mod_cast this
    have hsum := Finset.sum_le_sum hterm
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    refine le_trans hsum ?_
    have hsq : (T / 2) ^ 2 ≤ Real.log (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hll1 2
    have : ((n + 1 : ℕ) : ℝ) ≤ 2 * T := by
      rw [hT]; push_cast
      have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      linarith
    nlinarith

/-- Corollary: the reciprocal sum exceeds Erdős's suggested order `log log x` by an
unbounded factor. -/
theorem erdos_consecutive_reciprocal_growth_unbounded (hF : FordHypothesis) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      Filter.Tendsto (fun x : ℝ => recipSum (Set.range a) x / Real.log (Real.log x))
        Filter.atTop Filter.atTop := by
  obtain ⟨a, h1, h2, h3, c₁, c₂, x₀, hc₁, -, hb⟩ := erdos_consecutive_reciprocal_growth hF
  refine ⟨a, h1, h2, h3, ?_⟩
  have hll : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlin : Filter.Tendsto (fun x : ℝ => c₁ * Real.log (Real.log x)) Filter.atTop
      Filter.atTop := hll.const_mul_atTop hc₁
  apply Filter.tendsto_atTop_mono' _ _ hlin
  filter_upwards [Filter.eventually_ge_atTop x₀, hll.eventually_gt_atTop 0] with x hx hpos
  rw [le_div_iff₀ hpos]
  have := (hb x hx).1
  nlinarith
end ErdosConsecutiveReciprocalGrowth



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
          refine prod_le_prod (fun p hp => ?_) hterm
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
          prod_le_prod (fun p hp => inv_nonneg.2 (by linarith [hhalf p hp])) hfac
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

open Filter Topology
open scoped Classical
open Prove2MeReciprocalGrowth

lemma mass_eq_recipSum (a : ℕ → ℕ) (hmono : StrictMono a) (hpos : ∀ i, 0 < a i) (x : ℝ) :
    mass a x = ErdosConsecutiveReciprocalGrowth.recipSum (Set.range a) x := by
  classical
  unfold mass ErdosConsecutiveReciprocalGrowth.recipSum
  have hlt : ∀ i : ℕ, i < a i := by
    intro i
    induction i with
    | zero => exact hpos 0
    | succ i ih =>
        have h1 : i + 1 ≤ a i := ih
        have h2 : a i < a (i + 1) := hmono (Nat.lt_succ_self i)
        omega
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun i => a i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hax⟩
    rw [Finset.mem_range] at hir
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hax), ⟨i, rfl⟩⟩
  · intro i _ j _ h
    exact hmono.injective h
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, i, rfl⟩
    rw [Finset.mem_range] at hmr
    have hx : (a i : ℝ) < x := Nat.lt_ceil.mp hmr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hx⟩, rfl⟩
    have := hlt i
    omega
  · intro i hi
    simp [one_div]

theorem solution :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ i j k : ℕ, i + 2 ≤ j → (∑ t ∈ Finset.Ico i j, a t) ≠ a k) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ x : ℝ in atTop,
        c * (Real.log (Real.log x))^2 ≤ mass a x ∧
        mass a x ≤ C * (Real.log (Real.log x))^2 := by
  obtain ⟨a, hmono, hpos, hh, c1, c2, x0, hc1, hc2, hb⟩ :=
    ErdosReciprocalGrowthDivisorBound.erdos_consecutive_reciprocal_growth
  refine ⟨a, hmono, hpos, ?_, ?_⟩
  · intro i j k hij hsum
    exact (hh k i j hij) hsum.symm
  · refine ⟨min c1 c2, max c1 c2, lt_min hc1 hc2, ?_, ?_⟩
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
    · refine Filter.eventually_atTop.mpr ⟨x0, fun x hx => ?_⟩
      have h := hb x hx
      rw [mass_eq_recipSum a hmono hpos x]
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) h.1
      · exact le_trans h.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
