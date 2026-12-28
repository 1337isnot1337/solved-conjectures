import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The eigenvalues of the one-intersection graph

With `k = q + 1` and `n = q² + q + 1`, the scalar `eig q j` is the eigenvalue on the `j`-th
eigenspace. For `q ≥ 2` the least eigenvalue is `-C(q²-1, q-1)`. It is attained at `j = 1, 2` and
at no `j ≥ 3`.
-/

namespace OneIntersectionCocliques

/-- Number of `k`-sets that contain a given `j`-set `J` and meet a given `k`-set `K` in one
point, when `J` and `K` are disjoint. Here `k = q + 1` and `K` has `q²` points outside. -/
def countZero (q j : ℕ) : ℕ := if j ≤ q then (q + 1) * (q ^ 2 - j).choose (q - j) else 0

/-- The same number when `J` and `K` have one common point. -/
def countOne (q j : ℕ) : ℕ := (q ^ 2 + 1 - j).choose (q + 1 - j)

/-- The eigenvalue on the `j`-th eigenspace. -/
def eig (q j : ℕ) : ℝ := (-1) ^ j * ((countZero q j : ℝ) - j * countOne q j)

theorem choose_le_shift (a b d : ℕ) : a.choose b ≤ (a + d).choose (b + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := Nat.choose_succ_succ (a + d) (b + d)
    simp only [Nat.succ_eq_add_one] at this
    rw [← add_assoc, ← add_assoc]
    omega

/-- The formula for the eigenvalues in the written proof, for `j ≤ q`. -/
theorem eig_eq (q j : ℕ) (hj : j ≤ q) (hq : 1 ≤ q) : eig q j =
    (-1) ^ j * ((q + 1 - j) * ((q ^ 2 - j).choose (q - j) : ℝ)
      - j * ((q ^ 2 - j).choose (q + 1 - j) : ℝ)) := by
  have hqq : q ≤ q ^ 2 := by nlinarith
  have h := Nat.choose_succ_succ (q ^ 2 - j) (q - j)
  simp only [Nat.succ_eq_add_one] at h
  rw [show q ^ 2 - j + 1 = q ^ 2 + 1 - j by omega, show q - j + 1 = q + 1 - j by omega] at h
  simp only [eig, countZero, countOne, ite_eq_left hj, h]
  push_cast
  ring

/-- The last eigenvalue is `(-1)^q (q+1)`. -/
theorem eig_last (q : ℕ) : eig q (q + 1) = (-1) ^ q * (q + 1) := by
  simp [eig, countZero, countOne, pow_succ]
  ring

theorem eig_zero (q : ℕ) (hq : 1 ≤ q) :
    eig q 0 = (q ^ 2 + q) * ((q ^ 2 - 1).choose (q - 1) : ℝ) := by
  have hqq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have h := Nat.add_one_mul_choose_eq (q ^ 2 - 1) (q - 1)
  rw [Nat.sub_add_cancel hqq, Nat.sub_add_cancel hq] at h
  have h' : (q : ℝ) ^ 2 * ((q ^ 2 - 1).choose (q - 1) : ℝ) = ((q ^ 2).choose q : ℝ) * q := by
    exact_mod_cast h
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h2 : ((q ^ 2).choose q : ℝ) = q * ((q ^ 2 - 1).choose (q - 1) : ℝ) := by
    apply mul_right_cancel₀ hq0
    linear_combination -h'
  simp only [eig, countZero, countOne]
  simp [h2]
  ring

theorem eig_one (q : ℕ) (hq : 1 ≤ q) : eig q 1 = -((q ^ 2 - 1).choose (q - 1) : ℝ) := by
  have hqq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have h := Nat.choose_succ_right_eq (q ^ 2 - 1) (q - 1)
  rw [Nat.sub_add_cancel hq, show q ^ 2 - 1 - (q - 1) = q ^ 2 - q by omega] at h
  have hle : q ≤ q ^ 2 := by nlinarith
  have h' : ((q ^ 2 - 1).choose q : ℝ) * q
      = ((q ^ 2 - 1).choose (q - 1) : ℝ) * ((q : ℝ) ^ 2 - q) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub hle] at this
    exact this
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h2 : ((q ^ 2 - 1).choose q : ℝ) = (q - 1) * ((q ^ 2 - 1).choose (q - 1) : ℝ) := by
    apply mul_right_cancel₀ hq0
    linear_combination h'
  rw [eig_eq q 1 hq hq, Nat.add_sub_cancel, h2]
  push_cast
  ring

/-- `C(q²-1, q-1) = (q+1) C(q²-2, q-2)`. -/
theorem least_eq (q : ℕ) (hq : 2 ≤ q) :
    ((q ^ 2 - 1).choose (q - 1) : ℝ) = (q + 1) * ((q ^ 2 - 2).choose (q - 2) : ℝ) := by
  have hqq : 4 ≤ q ^ 2 := by nlinarith
  have h := Nat.add_one_mul_choose_eq (q ^ 2 - 2) (q - 2)
  rw [show q ^ 2 - 2 + 1 = q ^ 2 - 1 by omega, show q - 2 + 1 = q - 1 by omega] at h
  have h' : ((q : ℝ) ^ 2 - 1) * ((q ^ 2 - 2).choose (q - 2) : ℝ)
      = ((q ^ 2 - 1).choose (q - 1) : ℝ) * (q - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (show 1 ≤ q ^ 2 by omega), Nat.cast_sub (show 1 ≤ q by omega)] at this
    exact this
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
  apply mul_right_cancel₀ hq0
  linear_combination -h'

theorem eig_two (q : ℕ) (hq : 2 ≤ q) : eig q 2 = -((q ^ 2 - 1).choose (q - 1) : ℝ) := by
  have hqq : 4 ≤ q ^ 2 := by nlinarith
  have h := Nat.choose_succ_right_eq (q ^ 2 - 2) (q - 2)
  rw [show q - 2 + 1 = q - 1 by omega, show q ^ 2 - 2 - (q - 2) = q ^ 2 - q by omega] at h
  have hle : q ≤ q ^ 2 := by nlinarith
  have h' : ((q ^ 2 - 2).choose (q - 1) : ℝ) * (q - 1)
      = ((q ^ 2 - 2).choose (q - 2) : ℝ) * ((q : ℝ) ^ 2 - q) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub hle, Nat.cast_sub (show 1 ≤ q by omega)] at this
    exact this
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((q ^ 2 - 2).choose (q - 1) : ℝ) = q * ((q ^ 2 - 2).choose (q - 2) : ℝ) := by
    apply mul_right_cancel₀ hq0
    linear_combination h'
  rw [eig_eq q 2 hq (by omega), show q + 1 - 2 = q - 1 by omega, h2, least_eq q hq]
  push_cast
  ring

/-- Every eigenvalue with index at least three is larger than the least one. -/
theorem least_lt_eig (q j : ℕ) (hq : 2 ≤ q) (hj : 3 ≤ j) (hjq : j ≤ q + 1) :
    -((q ^ 2 - 1).choose (q - 1) : ℝ) < eig q j := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · obtain rfl : j = 2 + 1 := by omega
    rw [eig_last]
    have : (0 : ℝ) ≤ ((2 ^ 2 - 1).choose (2 - 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith
  have hq3 : 3 ≤ q := hq3
  have hqq : 3 * q ≤ q ^ 2 := by nlinarith
  have hc := Nat.choose_succ_succ (q ^ 2 - 3) (q - 3)
  simp only [Nat.succ_eq_add_one] at hc
  rw [show q ^ 2 - 3 + 1 = q ^ 2 - 2 by omega, show q - 3 + 1 = q - 2 by omega] at hc
  have p1 : 0 < (q ^ 2 - 3).choose (q - 3) := Nat.choose_pos (by omega)
  have p2 : 0 < (q ^ 2 - 3).choose (q - 2) := Nat.choose_pos (by omega)
  rw [least_eq q hq]
  set c := (q ^ 2 - 2).choose (q - 2) with hcdef
  have hq0 : (0 : ℝ) < q + 1 := by positivity
  rcases Nat.lt_or_ge q j with h | h
  · obtain rfl : j = q + 1 := by omega
    rw [eig_last]
    have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
    rcases neg_one_pow_eq_or ℝ q with h | h <;> rw [h] <;> nlinarith
  · have b1 := choose_le_shift (q ^ 2 - j) (q + 1 - j) (j - 3)
    rw [show q ^ 2 - j + (j - 3) = q ^ 2 - 3 by omega,
      show q + 1 - j + (j - 3) = q - 2 by omega] at b1
    have b2 := choose_le_shift (q ^ 2 - j) (q - j) (j - 3)
    rw [show q ^ 2 - j + (j - 3) = q ^ 2 - 3 by omega,
      show q - j + (j - 3) = q - 3 by omega] at b2
    rw [eig_eq q j h (by omega)]
    have b1' : ((q ^ 2 - j).choose (q + 1 - j) : ℝ) < c := by
      exact_mod_cast (show (q ^ 2 - j).choose (q + 1 - j) < c by omega)
    have b2' : ((q ^ 2 - j).choose (q - j) : ℝ) < c := by
      exact_mod_cast (show (q ^ 2 - j).choose (q - j) < c by omega)
    have a1 : (0 : ℝ) ≤ ((q ^ 2 - j).choose (q + 1 - j) : ℝ) := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ ((q ^ 2 - j).choose (q - j) : ℝ) := Nat.cast_nonneg _
    generalize ((q ^ 2 - j).choose (q + 1 - j) : ℝ) = X at *
    generalize ((q ^ 2 - j).choose (q - j) : ℝ) = Y at *
    have j1 : (j : ℝ) ≤ q := by exact_mod_cast h
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have e1 : (j : ℝ) * X ≤ (q + 1) * X := by nlinarith
    have e2 : ((q : ℝ) + 1 - j) * Y ≤ (q + 1) * Y := by nlinarith
    have e3 : ((q : ℝ) + 1) * X < (q + 1) * c := by nlinarith
    have e4 : ((q : ℝ) + 1) * Y < (q + 1) * c := by nlinarith
    have e5 : 0 ≤ (j : ℝ) * X := mul_nonneg j0 a1
    have e6 : 0 ≤ ((q : ℝ) + 1 - j) * Y := mul_nonneg (by linarith) a2
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith

/-- `n C(n-2, k-2) = C(n, k)` for `n = q² + q + 1` and `k = q + 1`. -/
theorem star_mul (q : ℕ) (hq : 1 ≤ q) :
    (q ^ 2 + q + 1) * (q ^ 2 + q - 1).choose (q - 1) = (q ^ 2 + q + 1).choose (q + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (q ^ 2 + q) q
  have h2 := Nat.add_one_mul_choose_eq (q ^ 2 + q - 1) (q - 1)
  rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel (by omega : 1 ≤ q ^ 2 + q)] at h2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q * (q + 1) by positivity)
  calc _ = (q ^ 2 + q + 1) * ((q ^ 2 + q) * (q ^ 2 + q - 1).choose (q - 1)) := by ring
    _ = ((q ^ 2 + q + 1) * (q ^ 2 + q).choose q) * q := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

end OneIntersectionCocliques
