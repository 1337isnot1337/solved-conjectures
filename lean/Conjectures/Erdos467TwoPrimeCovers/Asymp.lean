import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary asymptotic facts

Chebyshev-type bounds for `π` in the form used here (from `Mathlib.NumberTheory.Chebyshev`),
and eventual inequalities between iterated logarithms.
-/

namespace Erdos467TwoPrimeCovers

open Real Filter

/-- Chebyshev's lower bound, for natural numbers. -/
theorem pi_nat_ge {x : ℕ} (hx : 2 ≤ x) :
    (((x : ℝ) - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x ≤ Nat.primeCounting x := by
  have h := Chebyshev.pi_ge' (x := (x : ℝ)) (by exact_mod_cast hx)
  rwa [Nat.floor_natCast] at h

/-- Chebyshev's upper bound, for natural numbers. -/
theorem pi_nat_le {y : ℕ} (hy : 2 ≤ y) :
    (Nat.primeCounting y : ℝ) ≤ 2 * Real.log 4 * y / Real.log y + √(y : ℝ) := by
  have h := Chebyshev.pi_le_log4_mul_div (x := (y : ℝ)) (by exact_mod_cast hy)
  rw [Nat.floor_natCast] at h
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have : Real.log √(y : ℝ) = Real.log y / 2 := by
    rw [Real.log_sqrt hy0]
  rw [this] at h
  have e : Real.log 4 * y / (Real.log y / 2) = 2 * Real.log 4 * y / Real.log y := by
    rw [div_div_eq_mul_div]; ring
  linarith [e ▸ h]

theorem ev_mul_log_le (M : ℝ) : ∀ᶠ t : ℝ in atTop, M * Real.log t ≤ t := by
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have := Real.log_nonneg ht
    nlinarith
  · have h := (Real.isLittleO_log_id_atTop).bound (show 0 < 1 / M by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t h1 ht
    rw [Real.norm_of_nonneg (Real.log_nonneg ht), id, Real.norm_of_nonneg (by linarith)] at h1
    have := mul_le_mul_of_nonneg_left h1 hM.le
    rwa [← mul_assoc, mul_one_div_cancel hM.ne', one_mul] at this

theorem ev_log_le_sqrt {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℝ in atTop, Real.log t ≤ c * √t := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t h1 ht
  rw [Real.norm_of_nonneg (Real.log_nonneg ht), Real.norm_of_nonneg (by positivity)] at h1
  rwa [Real.sqrt_eq_rpow]

theorem ev_sq_le_exp (M : ℝ) : ∀ᶠ t : ℝ in atTop, M * t ^ 2 ≤ Real.exp t := by
  have h := (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop M)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t h1 ht
  rwa [le_div_iff₀ (by positivity)] at h1

theorem tendsto_L1 : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_L2 : Tendsto (fun x : ℕ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L1

theorem tendsto_L3 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2

/-- `log (a t / log t) ≥ 0.85 log t` once `log t ≥ 1`, for every `a ≥ 3`. -/
theorem log_ratio_ge {a t L : ℝ} (ha : 3 ≤ a) (hL : 1 ≤ L) (hLt : L = Real.log t)
    (ht : 0 < t) : 0.85 * L ≤ Real.log (a * t / L) := by
  have hL0 : 0 < L := by linarith
  rw [Real.log_div (by positivity) hL0.ne', Real.log_mul (by linarith) ht.ne', ← hLt]
  have he := Real.exp_one_gt_d9
  have h1 := Real.log_le_sub_one_of_pos (show 0 < L / (3 * Real.exp 1) by positivity)
  rw [Real.log_div hL0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have h3 : Real.log 3 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have h4 : L / (3 * Real.exp 1) ≤ 0.15 * L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

end Erdos467TwoPrimeCovers
