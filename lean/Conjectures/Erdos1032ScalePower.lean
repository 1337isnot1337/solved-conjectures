import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! A dyadic multiple of h fits into at most h more bits as soon as h dominates the fixed coefficient. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

theorem square (h : ℕ) (large : 4 ≤ h) : h*h ≤ 2^h := by
  induction h,large using Nat.le_induction with
  | base => decide
  | succ h large ih =>
    rw [pow_succ]
    have x := Nat.mul_le_mul_right h large
    rw [mul_add,mul_one,add_mul,one_mul]
    omega

theorem dyadic {D h : ℕ} (positive : 1 ≤ D) (big : 4 ≤ h) (start : D ≤ h) :
    ∃ u : ℕ, u ≤ h ∧ D*h ≤ 2^u ∧ 2^u ≤ 2*(D*h) := by
  have top : D*h ≤ 2^h := (Nat.mul_le_mul_right _ start).trans (square h big)
  have exists_power : ∃ u : ℕ, D*h ≤ 2^u := ⟨h,top⟩
  let u := Nat.find exists_power
  refine ⟨u,Nat.find_min' exists_power top,Nat.find_spec exists_power,?_⟩
  have pos := Nat.le_mul_of_pos_left h positive
  by_cases first : u = 0
  · rw [first,pow_zero]
    omega
  have low : ¬ D*h ≤ 2^(u-1) := Nat.find_min exists_power (show u-1 < u by omega)
  rw [show u = (u-1)+1 by omega,pow_succ]
  omega

end
end Erdos1032.Scale
