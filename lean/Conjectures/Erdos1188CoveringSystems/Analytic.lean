import Conjectures.Erdos1188CoveringSystems.Count
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Analytic estimates

* `hdiv_of_le`: the supply of squarefree divisors needed by `build` exists once
  `u ≥ 8 h⁴` (from Chebyshev's lower bound `Chebyshev.pi_ge`, in Mathlib).
* `loglog_ratio_le`: the ratio `log x / log Z` is at most about `2`.

The tail `∑_{Z<p≤x} 1/p` is bounded in `Mertens.lean` (`mertens_tail_proved`).
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Filter

theorem two_mul_succ_le_four_pow (u : ℕ) (hu : 2 ≤ u) : 2 * (2 * u + 1) ≤ 4 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]; omega

/-- Chebyshev: `π(4^u) * (4u) ≥ 4^u` for `u ≥ 2`. -/
theorem pi_four_pow_ge (u : ℕ) (hu : 2 ≤ u) :
    (4 : ℝ) ^ u ≤ ((Nat.primesLE (2 ^ (2 * u))).card : ℝ) * (4 * u) := by
  have hy : (2 : ℕ) ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
  rw [hy, Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_ge (4 ^ u)
  set N := ((4 ^ u : ℕ)).primeCounting
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hlogy : Real.log ((4 ^ u : ℕ) : ℝ) = (2 * u) * Real.log 2 := by
    push_cast
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hy1 : Real.log (((4 ^ u : ℕ) : ℝ) + 1) ≤ (2 * u + 1) * Real.log 2 := by
    have h1 : (((4 ^ u : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * u + 1) := by
      have : (4 : ℝ) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
      push_cast; rw [this, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ (2 * u) := one_le_pow₀ (by norm_num)
      linarith
    calc Real.log (((4 ^ u : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 * u + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = (2 * u + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hsmall : (2 : ℝ) * (2 * u + 1) ≤ ((4 ^ u : ℕ) : ℝ) := by
    exact_mod_cast two_mul_succ_le_four_pow u hu
  have hpos : (0 : ℝ) < (2 * u) * Real.log 2 := by positivity
  rw [hlogy, div_le_iff₀ hpos] at hpi
  have : ((4 ^ u : ℕ) : ℝ) * Real.log 2 / 2 ≤ (N : ℝ) * (2 * u * Real.log 2) := by
    nlinarith
  have h4 : ((4 ^ u : ℕ) : ℝ) = (4 : ℝ) ^ u := by push_cast; ring
  rw [h4] at this
  nlinarith

/-- **The divisor supply hypothesis of `build` holds for `u ≥ 8 h⁴`.** -/
theorem hdiv_of_le (h u : ℕ) (hh : 100 ≤ h) (hu : 8 * h ^ 4 ≤ u) :
    2 ^ (h * h * u - 2 * (h * u)) ≤ (Nat.primesLE (2 ^ (2 * u))).card.choose (h * h / 2) := by
  set N := (Nat.primesLE (2 ^ (2 * u))).card with hN
  set j := h * h / 2 with hj
  set v := u / h with hv
  set m := 2 * u - 2 * v with hm
  have hh0 : 0 < h := by omega
  have hvu : v ≤ u := Nat.div_le_self u h
  have hvh : v * h ≤ u := Nat.div_mul_le_self u h
  have huv : u < h * (v + 1) := by
    have := Nat.lt_mul_div_succ u hh0; rw [hv]; linarith
  have hv8 : 8 * h ^ 3 ≤ v := by
    rw [hv, Nat.le_div_iff_mul_le hh0]
    calc 8 * h ^ 3 * h = 8 * h ^ 4 := by ring
      _ ≤ u := hu
  have h2v : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
  have h2v' : 8 * h ^ 3 ≤ 2 ^ v := hv8.trans (Nat.lt_two_pow_self).le
  -- 4^u = 2^m * 4^v ≥ 2^m * 8 h² u
  have h4v : 8 * (h * h) * u ≤ 4 ^ v := by
    have : 4 ^ v = 2 ^ v * 2 ^ v := by rw [← mul_pow]; norm_num
    rw [this]
    calc 8 * (h * h) * u ≤ 8 * (h * h) * (h * (v + 1)) := by gcongr
      _ = (v + 1) * (8 * h ^ 3) := by ring
      _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul h2v h2v'
  have hsplit : 2 ^ (2 * u) = 2 ^ m * 4 ^ v := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have hu2 : 2 ≤ u := by nlinarith
  have hpi := pi_four_pow_ge u hu2
  have hNm : 2 * (h * h) * 2 ^ m ≤ N := by
    have h1 : ((2 ^ m * (8 * (h * h) * u) : ℕ) : ℝ) ≤ (4 : ℝ) ^ u := by
      have : 2 ^ m * (8 * (h * h) * u) ≤ 4 ^ u := by
        calc 2 ^ m * (8 * (h * h) * u) ≤ 2 ^ m * 4 ^ v := Nat.mul_le_mul_left _ h4v
          _ = 2 ^ (2 * u) := hsplit.symm
          _ = 4 ^ u := by rw [pow_mul]; norm_num
      exact_mod_cast this
    have h2 : ((2 * (h * h) * 2 ^ m : ℕ) : ℝ) * (4 * u) ≤ (N : ℝ) * (4 * u) := by
      have := h1.trans hpi
      push_cast at this ⊢
      linarith
    have hu0 : (0 : ℝ) < 4 * u := by positivity
    exact_mod_cast le_of_mul_le_mul_right h2 hu0
  have hj2 : 2 * j ≤ h * h := Nat.mul_div_le (h * h) 2
  have hj1 : 1 ≤ j := by rw [hj]; apply Nat.le_div_iff_mul_le (by norm_num) |>.2; nlinarith
  have hjm : j * 2 ^ m ≤ N + 1 - j := by
    have : j + j * 2 ^ m ≤ N := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc j + j * 2 ^ m ≤ 2 * j * 2 ^ m := by nlinarith
        _ ≤ 2 * (h * h) * 2 ^ m := by gcongr; omega
        _ ≤ N := hNm
    omega
  have hmj : h * h * u - 2 * (h * u) ≤ m * j := by
    -- m * j = 2 (u - v) j ≥ (u - v)(h² - 1)
    have h1 : h * h ≤ 2 * j + 1 := by
      have := Nat.div_add_mod (h * h) 2
      have := Nat.mod_lt (h * h) (show 0 < 2 by norm_num)
      omega
    have h2 : m * j = (u - v) * (2 * j) := by rw [hm]; rw [← Nat.mul_sub]; ring
    have h3 : (u - v) * (h * h) ≤ (u - v) * (2 * j) + (u - v) := by
      calc (u - v) * (h * h) ≤ (u - v) * (2 * j + 1) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have h4 : v * (h * h) ≤ h * u := by
      calc v * (h * h) = (v * h) * h := by ring
        _ ≤ u * h := Nat.mul_le_mul_right _ hvh
        _ = h * u := by ring
    have h5 : u ≤ h * u := Nat.le_mul_of_pos_left u hh0
    have h6 : (u - v) * (h * h) + v * (h * h) = u * (h * h) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hvu]
    have h7 : u - v ≤ u := Nat.sub_le u v
    rw [h2]
    have : h * h * u = u * (h * h) := by ring
    omega
  -- choose bound
  have hch := Nat.pow_le_choose (α := ℝ) j N
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : (2 : ℝ) ^ (m * j) ≤ (N.choose j : ℝ) := by
    have e1 : (2 : ℝ) ^ (m * j) = ((j : ℝ) * 2 ^ m) ^ j / (j : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm m j]; field_simp
    rw [e1]
    refine le_trans ?_ hch
    have hA : ((j : ℝ) * 2 ^ m) ^ j ≤ ((N + 1 - j : ℕ) : ℝ) ^ j := by
      gcongr; exact_mod_cast hjm
    calc ((j : ℝ) * 2 ^ m) ^ j / (j : ℝ) ^ j ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j : ℝ) ^ j := by
          gcongr
      _ ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j.factorial : ℝ) := by
          gcongr
  have : 2 ^ (m * j) ≤ N.choose j := by exact_mod_cast key
  exact (Nat.pow_le_pow_right (by norm_num) hmj).trans this

end Erdos1188CoveringSystems
