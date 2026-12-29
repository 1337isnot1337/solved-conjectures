import Conjectures.BugeaudDigitFrequencies.Basic
import Conjectures.QueffelecContinuedFractionNormal.Defs

/-!
# Reading digits of a digit series
-/

namespace QueffelecContinuedFractionNormal

open BugeaudDigitFrequencies Finset

theorem digit_ofDigits {b : ℕ} (hb : 2 ≤ b) (g : ℕ → Fin b)
    (h : ∀ n, ∃ i, n ≤ i ∧ (g i : ℕ) ≠ b - 1) (i : ℕ) : digit b (Real.ofDigits g) i = g i := by
  have tail : ∀ n, 0 ≤ Real.ofDigits (fun k => g (k + n)) ∧ Real.ofDigits (fun k => g (k + n)) < 1 :=
    fun n => ⟨Real.ofDigits_nonneg _, ofDigits_lt_one hb _ (by
      obtain ⟨i, hi, hi'⟩ := h n
      exact ⟨i - n, by rwa [Nat.sub_add_cancel hi]⟩)⟩
  have h1 : Int.fract ((b : ℝ) ^ i * Real.ofDigits g) = Real.ofDigits (fun k => g (k + i)) := by
    rw [mul_comm, ofDigits_mul_pow hb, Int.fract_natCast_add]
    exact Int.fract_eq_self.2 (tail i)
  have h2 := ofDigits_mul_pow hb (fun k => g (k + i)) 1
  rw [pow_one] at h2
  have h3 : pref (fun k => g (k + i)) 1 = g i := by simp [pref]
  have h4 : (fun k => (fun k => g (k + i)) (k + 1)) = fun k => g (k + (i + 1)) := by
    funext k; exact congrArg g (by ring)
  rw [h3, h4] at h2
  rw [digit, h1, mul_comm, h2, Nat.floor_eq_iff (by have := (tail (i + 1)).1; positivity)]
  constructor <;> linarith [(tail (i + 1)).1, (tail (i + 1)).2]

/-- The first `n` digits as an integer, as a sum over the positions of the ones. -/
theorem pref_eq_sum {b : ℕ} (g : ℕ → Fin b) (n : ℕ) :
    pref g n = ∑ i ∈ range n, (g i : ℕ) * b ^ (n - 1 - i) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, ih, sum_range_succ, mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have : n - i = n - 1 - i + 1 := by have := mem_range.1 hi; omega
    rw [this, pow_succ]; ring

end QueffelecContinuedFractionNormal
