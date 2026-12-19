import Conjectures.Erdos1188CoveringSystems.Count
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.Exponential

/-!
# Elementary prime-sum estimates

This file proves the two analytic inputs of the lower bound that earlier versions of the
development took as hypotheses.

* `smoothPartBound : SmoothPartBound`: `∑_{n ≤ x} log s_v(n) ≤ 6 x log v` for all `x` and
  all `v ≥ 2`.
* `mertens_tail_proved`: for every `η > 0` there is `T` such that
  `∑_{Z < p ≤ x} 1/p ≤ log log x - log log Z + η` whenever `T ≤ Z ≤ x`.

Both follow from Legendre's formula for `v_p(x!)`, the bounds `x^x/x! ≤ e^x` and `x! ≤ x^x`,
the primorial bound `p# ≤ 4^n` (Mertens' first theorem in the form
`log n - 3 ≤ ∑_{p ≤ n} log p / p ≤ log n + log 4`), and discrete partial summation.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Nat

/-- `∑_{p ≤ v} v_p(n) log p`. -/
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

/-- **Smooth-part estimate.** -/
theorem smoothPartBound : SmoothPartBound := by
  refine ⟨6, by norm_num, fun x v hv => ?_⟩
  have hvr : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  simp_rw [log_smoothPart_eq]
  rw [sum_Lsum]
  have hterm : ∀ p ∈ range (v + 1),
      ((x !).factorization p : ℝ) * Real.log p ≤ 2 * x * aP p := by
    intro p _
    unfold aP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := factorization_factorial_le_real hp x
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h2 : (x : ℝ) / ((p : ℝ) - 1) ≤ 2 * x / p := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      calc ((x !).factorization p : ℝ) * Real.log p ≤ 2 * x / p * Real.log p :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hl
        _ = 2 * x * (Real.log p / p) := by ring
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have hS := Sm_le v (by omega)
  have hl4 : Real.log 4 ≤ 2 * Real.log v := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_log (by norm_num) hvr
    push_cast; linarith
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have : 2 * (x : ℝ) * Sm v ≤ 6 * x * Real.log v := by
    have h1 : 2 * (x : ℝ) * Sm v ≤ 2 * x * (Real.log v + Real.log 4) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    nlinarith
  unfold Sm at this
  linarith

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

theorem mertens_tail_proved (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ Z x : ℕ, T ≤ Z → Z ≤ x →
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log x) - Real.log (Real.log Z) + η := by
  set K := (Real.log 4 + 3) / η with hK
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by positivity
  refine ⟨⌈Real.exp K⌉₊ + 2, fun Z x hZ hZx => ?_⟩
  have hZ2 : 2 ≤ Z := by omega
  have hb := tail_bound Z x hZ2 hZx
  have hZr : Real.exp K ≤ Z := by
    have := Nat.le_ceil (Real.exp K)
    have h2 : ((⌈Real.exp K⌉₊ : ℕ) : ℝ) ≤ Z := by exact_mod_cast (by omega : ⌈Real.exp K⌉₊ ≤ Z)
    linarith
  have hlogZ : K ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos K) hZr
    rwa [Real.log_exp] at this
  have hLZ : 0 < Real.log Z := lt_of_lt_of_le hK0 hlogZ
  have : (Real.log 4 + 3) / Real.log Z ≤ η := by
    rw [div_le_iff₀ hLZ]
    have : Real.log 4 + 3 = K * η := by rw [hK]; field_simp
    rw [this]
    nlinarith
  linarith

end Erdos1188CoveringSystems
