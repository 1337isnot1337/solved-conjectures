import Conjectures.CageLogBasic

/-! Product identities for the recurrence at both spectral endpoints. -/
namespace MooreGap.Cage.Log
open Finset Roots
noncomputable section

theorem addition (m n : ℕ) (x : ℝ) :
    p (m+n+2) x = p (m+1) x * p (n+1) x - p m x * p n x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.add_zero, p_step, p_one, p_zero]
    ring
  | one =>
    rw [p_step (m+1), p_step m, p_step 0, p_one, p_zero]
    ring
  | more n ih jh =>
    rw [← Nat.add_assoc m n 2, p_step (m+n+2),
      show m+n+2+1 = m+(n+1)+2 by omega, jh, ih, p_step (n+1), p_step n]
    ring

theorem even_step (n : ℕ) (x : ℝ) :
    p (2*(n+1)) x = p (n+1) x ^ 2 - p n x ^ 2 := by
  rw [show 2*(n+1) = n+n+2 by omega, addition, sq, sq]

theorem even_sum (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (n+1), evenAt x j) = p n x ^ 2 := by
  induction n with
  | zero => simp [evenAt,p_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,evenAt,even_step]
    ring

theorem determinant (n : ℕ) (x : ℝ) :
    p (n+1) x ^ 2 + p n x ^ 2 - x*p n x*p (n+1) x = 1 := by
  induction n with
  | zero => rw [p_one,p_zero]; ring
  | succ n ih =>
    rw [p_step]
    linear_combination ih

theorem difference (n : ℕ) (x : ℝ) :
    2 - (evenAt x (n+1) - evenAt x n) = (4-x^2)*p n x ^ 2 := by
  have prev : p (2*n) x = p n x ^ 2 - (x*p n x - p (n+1) x)^2 := by
    cases n with
    | zero => simp [p_zero,p_one]
    | succ n => rw [even_step,p_step]; ring
  rw [evenAt,evenAt,even_step,prev]
  linear_combination -2 * determinant n x

theorem main_eq (x : ℝ) : mainTerm (evenAt x) = factor x * p 256 x ^ 2 := by
  have h : evenAt x 0 = 1 := rfl
  rw [mainTerm, h, mul_one, even_sum 256, difference 256, factor]
  ring

end
end MooreGap.Cage.Log
