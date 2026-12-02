import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.SuccPred.Archimedean

/-! The binomial coefficient bound used in the weighted rook tail. -/

open Finset

namespace NemethSeberryShu

/-- After removing the common denominator, the binomial mass with parameter
`m / n` at `m` is at least the average of its `n + 1` masses. -/
theorem binomial_mode_mass_lower_bound (n m : ℕ) (hm : m ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose m * m ^ m * (n - m) ^ (n - m)) := by
  by_cases h : m = n
  · subst m
    simp only [Nat.choose_self, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hmn : m < n := lt_of_le_of_ne hm h
  let b (j : ℕ) := n.choose j * m ^ j * (n - m) ^ (n - j)
  have hstep (j : ℕ) (hj : j < n) :
      b (j + 1) * ((j + 1) * (n - m)) = b j * ((n - j) * m) := by
    dsimp [b]
    rw [show n - j = n - (j + 1) + 1 by omega]
    simp only [pow_succ]
    calc
      _ = (n.choose (j + 1) * (j + 1)) * (m ^ j * m * (n - m) ^ (n - (j + 1)) *
          (n - m)) := by ac_rfl
      _ = _ := by
        rw [Nat.choose_succ_right_eq, show n - (j + 1) + 1 = n - j by omega]
        ac_rfl
  have hincreasing : MonotoneOn b (Set.Iic m) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro j _ _ hj
    have hjm : j + 1 ≤ m := hj
    have hlo : (j + 1) * (n - m) ≤ (n - j) * m := by
      rw [mul_comm (n - j)]
      exact Nat.mul_le_mul hjm (by omega)
    have hmul := Nat.mul_le_mul_left (b j) hlo
    rw [← hstep j (by omega)] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have hdecreasing : AntitoneOn b (Set.Icc m n) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro j _ hj hj'
    have hjm : m ≤ j := hj.1
    have hjn : j + 1 ≤ n := hj'.2
    have hhi : (n - j) * m ≤ (j + 1) * (n - m) := by
      rw [mul_comm (n - j)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hmul := Nat.mul_le_mul_left (b j) hhi
    rw [← hstep j (by omega)] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have hpeak (j : ℕ) (hj : j ∈ range (n + 1)) : b j ≤ b m := by
    have hjn : j ≤ n := by simpa using hj
    by_cases h' : j ≤ m
    · exact hincreasing h' (le_refl m) h'
    · exact hdecreasing ⟨le_refl m, hm⟩ ⟨le_of_not_ge h', hjn⟩ (le_of_not_ge h')
  calc
    n ^ n = ∑ j ∈ range (n + 1), b j := by
      have hsum := add_pow m (n - m) n
      rw [Nat.add_sub_of_le hm] at hsum
      rw [hsum]
      apply sum_congr rfl
      intro j _
      dsimp [b]
      ac_rfl
    _ ≤ ∑ j ∈ range (n + 1), b m := sum_le_sum hpeak
    _ = _ := by simp [b]

end NemethSeberryShu
