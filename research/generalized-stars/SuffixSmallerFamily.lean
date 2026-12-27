import SuffixSmallerArithmetic

/-! # The full first-suffix rate on long and square suffixes -/

namespace Stars.Smaller

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {m g : ℕ} {δ β : R}

/-- Exact threshold for the long-suffix formula to reach the first volume. -/
theorem rate_long_iff (gap : 1 ≤ g) (long : 3 * g + 2 ≤ m) (hd : 0 ≤ δ) :
    (m : R) * δ ≤ rate m g δ β ↔
      (g : R) * (m - (g : R) - 1) * δ ≤ ((m : R) + (g : R)^2 - g - 2) * (β - δ) := by
  have gp : 1 ≤ (g : R) := by exact_mod_cast gap
  have pos : 0 < (g : R) := by positivity
  have nonneg : 0 ≤ (m : R) - 2 * g - 2 := by
    have le : 2 * (g : R) + 2 ≤ m := by exact_mod_cast (show 2 * g + 2 ≤ m by omega)
    linarith only [le]
  have cancel := congrArg (fun x => ((m : R) - 2 * g - 2) * x)
    (div_mul_cancel₀ (β - δ) pos.ne')
  rw [rate, ite_eq_left long]
  constructor
  · intro h
    have le := mul_le_mul_of_nonneg_left (min_le_right δ ((β - δ) / g)) nonneg
    linarith only [cancel, mul_le_mul_of_nonneg_left
      (h.trans (add_le_add_right le (((g : R) + 1) * β))) pos.le]
  intro growth
  rcases min_choice δ ((β - δ) / g) with h | h
  · rw [h]
    have le := (le_div_iff₀ pos).mp (min_eq_left_iff.mp h)
    have twice : 2 * δ ≤ β := by linarith only [le, mul_le_mul_of_nonneg_left gp hd]
    linarith only [mul_le_mul_of_nonneg_left twice (by positivity : 0 ≤ (g : R) + 1)]
  · rw [h]
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [cancel, growth]

theorem rate_long (gap : 1 ≤ g) (long : 3 * g + 2 ≤ m) (hd : 0 ≤ δ)
    (growth : (g : R) * (m - (g : R) - 1) * δ ≤ ((m : R) + (g : R)^2 - g - 2) * (β - δ)) :
    (m : R) * δ ≤ rate m g δ β :=
  (rate_long_iff gap long hd).mpr growth

/-- At m = (g+1)² the coefficients have a common factor g+1. -/
theorem rate_square (gap : 2 ≤ g) (square : m = (g + 1)^2) (hd : 0 ≤ δ)
    (growth : (g : R)^2 * δ ≤ (2 * g - 1 : R) * (β - δ)) : (m : R) * δ ≤ rate m g δ β := by
  apply rate_long (by omega) (by rw [square]; nlinarith) hd
  rw [show (m : R) = ((g : R) + 1)^2 by exact_mod_cast square]
  linarith only [mul_le_mul_of_nonneg_left growth (by positivity : 0 ≤ (g : R) + 1)]

end Stars.Smaller
