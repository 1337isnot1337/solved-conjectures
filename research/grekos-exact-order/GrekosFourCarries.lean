import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Signed carries for the order-four construction

Remove the highest digit to obtain the required terminal carry for the
shorter sum. This proves both directions of the carry test without
division. The size estimates apply to signed digits, including the
correction at digit zero.
-/

namespace GrekosFour
open Finset

variable {L : ℕ} {Q a : ℤ} {c d e : ℕ → ℤ}

/-- A signed digit equation holds exactly when the local carry equations
connect zero to the prescribed final carry. -/
theorem carries_iff :
    (∑ j ∈ range L, (d j - e j) * Q^j) = a * Q^L ↔
      ∃ c : ℕ → ℤ, c 0 = 0 ∧ c L = a ∧
        ∀ j < L, c j + d j - e j = Q * c (j+1) := by
  induction L generalizing a with
  | zero =>
    simp only [sum_range_zero, pow_zero, mul_one]
    constructor
    · exact fun h => ⟨fun _ => 0, rfl, h, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    · rintro ⟨c, h, ha, _⟩
      exact h.symm.trans ha
  | succ L ih =>
    rw [sum_range_succ, ← eq_sub_iff_add_eq, pow_succ', ← mul_assoc, mul_comm a Q,
      ← sub_mul, ih]
    constructor
    · rintro ⟨c, start, last, step⟩
      let f (j : ℕ) := if j = L+1 then a else c j
      have agree (j : ℕ) (hj : j ≤ L) : f j = c j := ite_eq_right (by omega)
      have finish : f (L+1) = a := ite_eq_left rfl
      refine ⟨f, (agree 0 (Nat.zero_le _)).trans start, finish, ?_⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · rw [finish, agree _ le_rfl]
        omega
      · rw [agree _ lt.le, agree _ lt]
        exact step j lt
    · rintro ⟨c, start, last, step⟩
      refine ⟨c, start, ?_, fun j hj => step j (by omega)⟩
      have top := step L (Nat.lt_succ_self _)
      rw [last] at top
      omega

/-- Under the digit bounds, every carry including the last stays in
the range from −50 to 50. -/
theorem carry_bound (large : 100 < Q) (bounds : ∀ j < L, |d j - e j| ≤ 30 * Q)
    (start : c 0 = 0) (step : ∀ j < L, c j + d j - e j = Q * c (j+1)) :
    ∀ j ≤ L, |c j| ≤ 50 := by
  have pos : 0 < Q := by omega
  intro j hj
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have prior := abs_le.mp (ih (Nat.le_of_lt hj))
    have digit := abs_le.mp (bounds j hj)
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← abs_of_pos pos, ← abs_mul, ← step j hj, abs_of_pos pos]
    exact abs_le.mpr (by omega)

/-- For arbitrary allowed digit sets, a solution exists exactly when the
bounded carry path can use an allowed digit at each step. -/
theorem digit_carries_iff {Digit : ℕ → Set ℤ} (large : 100 < Q)
    (bounds : ∀ j < L, ∀ t ∈ Digit j, |t - e j| ≤ 30 * Q) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) = a * Q^L) ↔
    ∃ d c : ℕ → ℤ, c 0 = 0 ∧ c L = a ∧ (∀ j ≤ L, |c j| ≤ 50) ∧
      ∀ j < L, d j ∈ Digit j ∧ c j + d j - e j = Q * c (j+1) := by
  constructor
  · rintro ⟨d, inside, eq⟩
    obtain ⟨c, start, last, step⟩ := carries_iff.mp eq
    have bound := carry_bound large (fun j hj => bounds j hj _ (inside j hj)) start step
    exact ⟨d, c, start, last, bound, fun j hj => ⟨inside j hj, step j hj⟩⟩
  rintro ⟨d, c, start, last, _, step⟩
  exact ⟨d, fun j hj => (step j hj).1,
    carries_iff.mpr ⟨c, start, last, fun j hj => (step j hj).2⟩⟩

/-- A guard discrepancy more than 50 from zero and from the next multiple
of Q rules out the entire equality, for any prescribed final carry. -/
theorem guard_discrepancy (large : 100 < Q) (bounds : ∀ j < L, |d j - e j| ≤ 30 * Q)
    {j : ℕ} (hj : j < L) (low : 50 < |d j - e j|) (high : |d j - e j| < Q - 50) :
    (∑ i ∈ range L, (d i - e i) * Q^i) ≠ a * Q^L := by
  intro eq
  obtain ⟨c, start, _, step⟩ := carries_iff.mp eq
  have small := abs_le.mp (carry_bound large bounds start step j hj.le)
  have pos : 0 < Q := by omega
  have near : |Q * c (j+1)| < Q := by
    rw [← step j hj]
    exact abs_lt.mpr (by have := abs_lt.mp high; omega)
  have tiny : |c (j+1)| < 1 := by
    apply (mul_lt_mul_iff_right₀ pos).mp
    rwa [mul_one, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
  have zero : c (j+1) = 0 := by have := abs_lt.mp tiny; omega
  have digit := step j hj
  rw [zero, mul_zero] at digit
  exact low.not_ge (abs_le.mpr (by omega))

/-- Three nonzero guard displays cannot balance at most two such displays. -/
theorem guard_triple (large : 51000 ≤ Q) (bounds : ∀ j < L, |d j - e j| ≤ 30 * Q)
    {j : ℕ} (hj : j < L) (three : d j = 3 * (Q / 1000))
    (two : 0 ≤ e j ∧ e j ≤ 2 * (Q / 1000)) :
    (∑ i ∈ range L, (d i - e i) * Q^i) ≠ a * Q^L := by
  apply guard_discrepancy (by omega) bounds hj
  · exact lt_abs.mpr (by omega)
  · exact abs_lt.mpr (by omega)

/-- At most six guard displays cannot balance the target digit Q/2. -/
theorem guard_omission (large : 51000 ≤ Q) (bounds : ∀ j < L, |d j - e j| ≤ 30 * Q)
    {j : ℕ} (hj : j < L) (six : 0 ≤ d j ∧ d j ≤ 6 * (Q / 1000))
    (target : e j = Q / 2) :
    (∑ i ∈ range L, (d i - e i) * Q^i) ≠ a * Q^L := by
  apply guard_discrepancy (by omega) bounds hj
  · exact lt_abs.mpr (by omega)
  · exact abs_lt.mpr (by omega)

end GrekosFour
