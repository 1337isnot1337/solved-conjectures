import Mathlib.Algebra.Polynomial.Derivative
import Conjectures.BukhZeroSumSphere.Eigen

/-!
# The eigenvalues

The three-term recurrence for the eigenvalues `qev n t j`, and the quadratic form in two
consecutive eigenvalues that does not increase with the degree.
-/

noncomputable section

open Polynomial

namespace BukhZeroSumSphere

/-- The moments with the sign and scale that occur in `qev`. -/
def smom (n : ℕ) (t : ℝ) (i : ℕ) : ℝ := (-(1 - t ^ 2)) ^ (i / 2) * mom n i

/-- The linear functional on polynomials with these moments. -/
def fn (n : ℕ) (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun i => smom n t i • LinearMap.id

theorem fn_monomial (n : ℕ) (t : ℝ) (i : ℕ) (a : ℝ) : fn n t (monomial i a) = smom n t i * a := by
  simp [fn, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem fn_pow (n : ℕ) (t : ℝ) (j : ℕ) : fn n t ((C t + X) ^ j) = qev n t j := by
  rw [add_comm, add_pow, map_sum, qev]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (X ^ i * C t ^ (j - i) * (j.choose i : ℝ[X])) =
    monomial i (t ^ (j - i) * j.choose i) by
      rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, C_eq_natCast]; ring, fn_monomial, smom]
  ring

theorem smom_rec {n : ℕ} (hn : 0 < n) (t : ℝ) (i : ℕ) :
    (n + i) * smom n t (i + 2) = -(1 - t ^ 2) * (i + 1) * smom n t i := by
  have : (0 : ℝ) < n + i := by positivity
  rw [smom, smom, mom, Nat.add_div_right _ two_pos, pow_succ]
  field_simp

/-- Integration by parts for the functional. -/
theorem fn_parts {n : ℕ} (hn : 0 < n) (t : ℝ) (F : ℝ[X]) :
    (n - 1) * fn n t (X * F) = fn n t ((-C (1 - t ^ 2) - X ^ 2) * derivative F) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial i a =>
    rw [X_mul_monomial, fn_monomial, derivative_monomial, sub_mul (-C _), ← C_neg, C_mul_monomial,
      X_pow_mul_monomial, map_sub, fn_monomial, fn_monomial]
    rcases i with - | i
    · simp [smom, mom]
    · have h := smom_rec hn t i
      rw [show i + 1 + 1 = i + 2 by ring, Nat.add_sub_cancel]
      push_cast
      linear_combination a * h

/-- The recurrence for the eigenvalues. -/
theorem qev_rec {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) :
    (j + n) * qev n t (j + 2) =
      (2 * (j + 1) + n - 1) * t * qev n t (j + 1) - (j + 1) * qev n t j := by
  have h := fn_parts hn t ((C t + X) ^ (j + 1))
  have h1 : X * (C t + X) ^ (j + 1) = (C t + X) ^ (j + 2) - t • (C t + X) ^ (j + 1) := by
    rw [smul_eq_C_mul]; ring
  have h2 : (-C (1 - t ^ 2) - X ^ 2) * derivative ((C t + X) ^ (j + 1)) =
      ((j + 1 : ℕ) : ℝ) • (-(C t + X) ^ j - (C t + X) ^ (j + 2) +
        (2 * t) • (C t + X) ^ (j + 1)) := by
    rw [derivative_pow, smul_eq_C_mul, smul_eq_C_mul]
    simp only [derivative_add, derivative_C, derivative_X, C_sub, C_mul, C_pow, C_1, zero_add,
      Nat.add_sub_cancel, mul_one, map_ofNat]
    ring
  rw [h1, h2, map_sub, map_smul, map_smul, map_add, map_sub, map_neg, map_smul] at h
  simp only [fn_pow, smul_eq_mul] at h
  push_cast at h
  linear_combination h

theorem qev_zero (n : ℕ) (t : ℝ) : qev n t 0 = 1 := by simp [qev, mom]

theorem qev_one (n : ℕ) (t : ℝ) : qev n t 1 = t := by simp [qev, mom, Finset.sum_range_succ]

theorem qev_succ_succ {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) :
    qev n t (j + 2) =
      ((2 * (j + 1) + n - 1) * t * qev n t (j + 1) - (j + 1) * qev n t j) / (j + n) := by
  have : (0 : ℝ) < j + n := by positivity
  rw [← qev_rec hn, mul_div_cancel_left₀ _ this.ne']

theorem qev_two {n : ℕ} (hn : 0 < n) (t : ℝ) : qev n t 2 = t ^ 2 - (1 - t ^ 2) / n := by
  have : (0 : ℝ) < n := by positivity
  have h := qev_succ_succ hn t 0
  rw [zero_add, qev_zero, zero_add, qev_one] at h
  rw [h]; push_cast; field_simp; ring

/-- The quadratic form in two consecutive eigenvalues. -/
def energy (n : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  qev n t (j + 1) ^ 2 - 2 * t * qev n t (j + 1) * qev n t j + qev n t j ^ 2

theorem energy_succ {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) :
    energy n t (j + 1) = (1 - t ^ 2) * qev n t (j + 1) ^ 2 +
      ((j + 1) / (j + n)) ^ 2 * (t * qev n t (j + 1) - qev n t j) ^ 2 := by
  have h0 : (0 : ℝ) < j + n := by positivity
  have h : qev n t (j + 2) - t * qev n t (j + 1) =
      (j + 1) / (j + n) * (t * qev n t (j + 1) - qev n t j) := by
    rw [qev_succ_succ hn]; field_simp; ring
  rw [energy, ← mul_pow, ← h]
  ring

theorem energy_le {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) : energy n t (j + 1) ≤ energy n t j := by
  rw [energy_succ hn]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((j + 1 : ℝ) / (j + n)) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (t * qev n t (j + 1) - qev n t j))
  rw [energy]
  linarith

theorem energy_antitone {n : ℕ} (hn : 0 < n) (t : ℝ) : Antitone (energy n t) :=
  antitone_nat_of_succ_le (energy_le hn t)

/-- All later eigenvalues are bounded by the quadratic form. -/
theorem qev_sq_le {n : ℕ} (hn : 0 < n) (t : ℝ) {j l : ℕ} (h : j ≤ l) :
    (1 - t ^ 2) * qev n t (l + 1) ^ 2 ≤ energy n t j := by
  refine le_trans ?_ (energy_antitone hn t h)
  rw [energy]
  nlinarith [sq_nonneg (t * qev n t (l + 1) - qev n t l)]

end BukhZeroSumSphere
