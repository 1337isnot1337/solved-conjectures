import Conjectures.MooreRootsBasic

namespace MooreGap.Factor
open Real Roots
noncomputable section

/-- The first weight determines the cosine at twice the first path angle. -/
theorem first_weight {k : ℕ} (h : 0 < k) :
    cos (2 / ((k : ℝ) + 1) * π) = 1 - ((k : ℝ)+1) * weight (⟨0,h⟩ : Fin k) := by
  have angle : 2 / ((k : ℝ)+1) * π = 2 * theta (⟨0,h⟩ : Fin k) := by
    rw [theta]
    simp only [Nat.cast_zero,zero_add,one_mul]
    ring
  rw [angle,cos_two_mul_eq_one_sub,weight]
  field_simp

end
end MooreGap.Factor
