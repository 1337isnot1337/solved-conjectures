import Conjectures.MooreRootsBasic

/-! The normalized odd walk polynomials for diameter four and six. -/

namespace MooreGap.Scalar
open Roots
noncomputable section

def R (z : ℝ) (m : ℕ) (x : ℝ) :=
  1 - P z 2 x / z + (if m = 3 then 0 else P z 4 x / z^2)

variable {z : ℝ} {m : ℕ}

theorem three (hz : 0 < z) (x : ℝ) : R z 3 x = 2 - x^2 / z := by
  norm_num [R,P]
  field_simp
  ring

theorem five (hz : 0 < z) (x : ℝ) :
    R z 5 x = 3 - 4*(x^2/z) + (x^2/z)^2 := by
  norm_num [R,P]
  field_simp
  ring

theorem relate (hm : m = 3 ∨ m = 5) (hz : 0 < z) (x : ℝ) :
    P z m x = x * (-z)^(m/2) * R z m x := by
  rcases hm with rfl|rfl
  · rw [three hz]
    norm_num [P]
    field_simp
    ring
  · rw [five hz]
    norm_num [P]
    field_simp
    ring

theorem magnitude (hm : m = 3 ∨ m = 5) (hz : 0 < z) (x : ℝ) :
    |P z m x| = |x| * z^(m/2) * |R z m x| := by
  rw [relate hm hz,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_pos hz]

end
end MooreGap.Scalar
