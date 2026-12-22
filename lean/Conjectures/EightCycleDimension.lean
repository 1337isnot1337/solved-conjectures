import Conjectures.EightCycleParameters

/-! Simple cubic error bounds suffice for the order and degree
exponents, whose leading coefficients are in the ratio three to two. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

variable {k U : ℕ}

theorem dimensions (hk : 0 < k) :
    (k+2)^2*(193+32*(k+1)^2) + k^2*(16*k^2-1) + 2 ≤ (48*k+3000)*k^3 := by
  have a : 1 ≤ k := hk
  have b : k ≤ k^2 := by nlinarith
  have c : k^2 ≤ k^3 := by nlinarith
  have d := Nat.mul_le_mul_left (k^2) (Nat.sub_le (16*k^2) 1)
  nlinarith only [a,b,c,d]

theorem order_upper (hk : 0 < k) (hu : 0 < U) :
    vertices k U ≤ (48*k+3000)*(U*k^3*columns k) := by
  have hc : 1 ≤ U*columns k := by unfold columns; exact Nat.succ_le_of_lt (by positivity)
  have le := Nat.mul_le_mul_right (U*columns k) (dimensions hk)
  unfold vertices box colors row B E area width P
  nlinarith only [hc,le]

theorem density_lower (hk : 0 < k) (hu : 0 < U) :
    32*k*(U*k^3*columns k) ≤ density k U + 2*(U*k^3*columns k) := by
  have a : k^2 ≤ k^3 := by
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
    exact Nat.le_mul_of_pos_right _ hk
  have le := Nat.mul_le_mul_left (U*columns k) a
  have ne : 0 < k^2 := by positivity
  have diff := Nat.mul_le_mul_left (2*U*k^2*columns k)
    (show 16*k^2 ≤ (16*k^2-1)+1 by omega)
  have lower := lower_degree (k:=k) hu
  rw [← degree_eq hu,width] at lower
  nlinarith only [le,diff,lower]

theorem choose_dimension (α : ℝ) (hα : 0 < α) (high : α < 2/3) :
    ∃ k : ℕ, 0 < k ∧ ∀ U : ℕ, 0 < U → α * vertices k U < density k U := by
  have gap : 0 < 32-48*α := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((3000*α+2)/(32-48*α))
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hp : 0 < k := by exact_mod_cast pos
  refine ⟨k,hp,fun U hu => ?_⟩
  let z : ℝ := (↑(U*k^3*columns k) : ℝ)
  have p : 0 < z := by unfold z columns; positivity
  have a : (vertices k U:ℝ) ≤ (48*k+3000)*z := by
    unfold z
    exact_mod_cast order_upper hp hu
  have b : 32*(k:ℝ)*z ≤ density k U + 2*z := by
    unfold z
    exact_mod_cast density_lower hp hu
  have scale : α*(48*k+3000)+2 < 32*k := by linarith only [(div_lt_iff₀ gap).mp hk]
  linarith only [mul_lt_mul_of_pos_right scale p,mul_le_mul_of_nonneg_left a hα.le,b]

end
end EightCycle.Power
