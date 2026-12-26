import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numerical bound for the maximum cut

Compare the lower bound for the independent-set sum with the upper bound
on the logarithm of the ratio of binomial coefficients. All comparisons
between logarithms use integer powers of positive rational numbers.
-/

namespace Boyer

private theorem log_rate {n x r d : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hl : n / 14 - x / 2 ≤ r) (hd : 191 / 30 ≤ d) :
    n / 10 * Real.log (46656 / 12500) - x * Real.log 3 ≤ r * Real.log d := by
  have h₁ : 7 * Real.log (46656 / 12500) ≤ 5 * Real.log (191 / 30) := by
    have h : ((46656 : ℝ) / 12500) ^ 7 ≤ (191 / 30) ^ 5 := by norm_num
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) h
  have h₂ : Real.log (191 / 30) ≤ 2 * Real.log 3 := by
    have h : (191 : ℝ) / 30 ≤ 3 ^ 2 := by norm_num
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) h
  calc
    _ ≤ (n / 14 - x / 2) * Real.log (191 / 30) := by
      linarith only [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₂ hx]
    _ ≤ r * Real.log (191 / 30) :=
      mul_le_mul_of_nonneg_right hl (Real.log_nonneg (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hd) hr

/-- Bound the exponent and the logarithmic contribution from the smaller
side of a maximum cut. Here the two sides have sizes a and b. -/
theorem high_rate {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hn : a + b = n)
    {D w : ℝ} (hd : D = ((a : ℝ) + 6 * b) / a)
    (hw : w = 23 * (n : ℝ) / (5 * (14 * (b : ℝ) - n))) :
    0 < D ∧ 0 ≤ w ∧ (a : ℝ) / D ≤ (n : ℝ) / 14 ∧
    (n : ℝ) / 10 * Real.log ((46656 : ℝ) / 12500) -
      ((b : ℝ) - (n : ℝ) / 2) * Real.log 3 ≤ (a : ℝ) / D * Real.log (1 + D * w) := by
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hn' : (n : ℝ) = a + (b : ℝ) := by rw [← hn, Nat.cast_add]
  have hden : 0 < (b : ℝ) * 14 - n := by linarith
  have hD : 0 < D := by rw [hd]; positivity
  have hdiff : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab'
  refine ⟨hD, by rw [hw, mul_comm 14]; positivity, ?_, ?_⟩
  · rw [hd, hn']
    field_simp
    linarith only [mul_nonneg hdiff (show 0 ≤ 13 * (a : ℝ) + 6 * b by positivity)]
  · apply log_rate (by positivity) (by linarith) (by positivity)
    · rw [hd, hn']
      field_simp
      linarith only [mul_nonneg hdiff (show 0 ≤ 30 * (b : ℝ) - 19 * a by linarith)]
    · rw [hd, hw, mul_comm 14]
      field_simp
      rw [hn']
      linarith only [mul_nonneg hdiff (show 0 ≤ 36 * (b : ℝ) - 13 * a by linarith)]

end Boyer
