import Conjectures.ABSSRowsCost

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section



theorem collision_price {b m X : ℝ} (large : 1024 ≤ X) (hb : 0 ≤ b) (width : b ≤ X)
    (mass : X^71 ≤ m) :
    selfCost b (X^50) m ≤ 8/X^19 ∧ rowCost b (X^50) m ≤ (X^720)⁻¹ := by
  have xp : 0 < X := by linarith
  have a : 8*b^2*X^50/m ≤ 8/X^19 := by
    calc
      _ ≤ 8*X^2*X^50/X^71 := by gcongr
      _ = _ := by field_simp
  constructor
  · unfold selfCost
    convert a using 1
    ring
  have p : 8/X^19 ≤ (X^18)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show X^19 = X*X^18 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have mp : 0 < m := lt_of_lt_of_le (by positivity) mass
  unfold rowCost
  calc
    _ ≤ ((X^18)⁻¹)^40 := pow_le_pow_left₀ (by positivity) (a.trans p) _
    _ = _ := by rw [inv_pow,← pow_mul]

theorem monomial {A X p : ℝ} {u v : ℕ} (hx : 1 ≤ X) (a : A ≤ X^u)
    (hp : 0 ≤ p) (h : p ≤ (X^v)⁻¹) (gap : u+19 ≤ v) : A*p ≤ 1/X^19 := by
  have xp : 0 < X := by linarith
  refine (mul_le_mul a h hp (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hx gap
end
end ABSS.Rows
