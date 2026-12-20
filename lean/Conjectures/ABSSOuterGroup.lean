import Conjectures.ABSSOuterShape
import Conjectures.ABSSPartRows

/-! Group sizes rounded upwards are feasible as soon as the number of vertices reaches the base scale. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter Equiv

variable {V : Type} [Fintype V] [DecidableEq V]

theorem size {d : ℝ} (large : 5 ≤ d) (n : d^(1.45:ℝ) ≤ Fintype.card V) :
    5 ≤ Fintype.card V ∧ ∃ B : ℝ, d^(1.45:ℝ) ≤ B ∧ B ≤ d^6 ∧ ∃ g : V → V,
      (∀ A, ((univ.filter fun x => g x = A).card:ℝ) ≤ 2*B) ∧
      ∀ x, B ≤ ((univ.filter fun y => g y = g x).card:ℝ) := by
  have dp : 0 < d := by linarith
  have one : 1 ≤ d := by linarith
  have base : d ≤ d^(1.45:ℝ) := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ) ≤ 1.45)
  have hp : 0 < ⌈d^(1.45:ℝ)⌉₊ := Nat.ceil_pos.mpr (dp.trans_le base)
  have room : ⌈d^(1.45:ℝ)⌉₊ ≤ Fintype.card V := Nat.ceil_le.mpr n
  have card : (5:ℝ) ≤ Fintype.card V := (large.trans base).trans n
  refine ⟨by exact_mod_cast card,⌈d^(1.45:ℝ)⌉₊,Nat.le_ceil _,?_,grouping hp room⟩
  have h : d^(1.45:ℝ) ≤ d^2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one (by norm_num)
  have big : 2 ≤ d^4 := by
    have t : d ≤ d^4 := by simpa using pow_le_pow_right₀ one (show 1 ≤ 4 by decide)
    linarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ d^(1.45:ℝ) by positivity)
  linarith only [ceil,h,mul_le_mul_of_nonneg_right big (sq_nonneg d),large.trans base]

end
end ABSS.Outer
