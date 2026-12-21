import Conjectures.MooreLimitBasic
import Conjectures.MooreRootsBasic

/-! We assign a sign to each root, including a fixed tie convention at zero. -/

namespace MooreGap.Nonlinear
open Finset Real
noncomputable section

def side (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def imbalance (S : Finset ℝ) := ∑ x ∈ S, side x

theorem side_cases (x : ℝ) : side x = 1 ∨ side x = -1 := by
  unfold side
  split <;> simp

theorem side_abs (x : ℝ) : |side x| = 1 := by
  rcases side_cases x with h|h <;> simp [h]

theorem side_sq (x : ℝ) : side x * side x = 1 := by
  rcases side_cases x with h|h <;> simp [h]

theorem imbalance_integer (S : Finset ℝ) : ∃ q : ℤ, imbalance S = (q:ℝ) := by
  refine ⟨∑ x ∈ S, if 0 ≤ x then (1:ℤ) else -1,?_⟩
  simp [imbalance,side]

theorem center {x z b : ℝ} (hz : 1 ≤ z)
    (close : |x^2 - 5*z^2| ≤ 4*b) :
    |x - side x * (√5*z)| ≤ 4*b/z := by
  have zp := zero_lt_one.trans_le hz
  have mag : z ≤ |x| + √5*z := by
    have lo : 1 ≤ √5 := by simp
    exact le_add_of_nonneg_of_le (abs_nonneg _) (le_mul_of_one_le_left zp.le lo)
  have eq : |x - side x * (√5*z)| = |(|x|) - √5*z| := by
    unfold side
    split
    next h => rw [abs_of_nonneg h,one_mul]
    next h =>
      rw [abs_of_neg (lt_of_not_ge h),neg_one_mul,
        show -x - √5*z = -(x - -(√5*z)) by ring,abs_neg]
  rw [eq,le_div_iff₀ zp]
  refine (mul_le_mul_of_nonneg_left mag (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (zp.trans_le mag),← abs_mul,mul_comm (|x| - √5*z),← sq_sub_sq, sq_abs,mul_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact close

structure Geometry (S : Finset ℝ) (z b : ℝ) : Prop where
  hz : 1 ≤ z
  hb : 1 ≤ b
  near : ∀ x ∈ S, |x - side x * (√5*z)| ≤ 4*b/z

end
end MooreGap.Nonlinear
