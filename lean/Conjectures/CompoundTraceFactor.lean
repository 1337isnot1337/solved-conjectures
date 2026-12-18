import Conjectures.CompoundTraceCore
import Mathlib.Data.Nat.Factorial.Basic

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem first_terms (a n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (a+n+1)*a*a^n := by rw [pow_succ];ring
      _ ≤ ((a+n)*(a+1))*a^n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a+n)*a^n*(a+1) := by ring
      _ ≤ a*(a+1)^n*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem growth (a : ℕ) (ha : 0 < a) : 2*a^a ≤ (a+1)^a := by
  apply Nat.le_of_mul_le_mul_left _ ha
  exact le_trans (le_of_eq (by ring)) (first_terms a a)

theorem factorial_bound (n : ℕ) : n.factorial * 2^(n-1) ≤ n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    calc
      _ = (n+1)*(2*(n.factorial*2^(n-1))) := by
        rw [Nat.factorial_succ,Nat.add_sub_cancel,
          show (2:ℕ)^n = 2*2^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hp]]
        ring
      _ ≤ (n+1)*(2*n^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ ≤ (n+1)*(n+1)^n := Nat.mul_le_mul_left _ (growth n hp)
      _ = _ := (pow_succ' _ _).symm

end
end CompoundTrace
