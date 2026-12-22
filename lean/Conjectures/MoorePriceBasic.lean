import Conjectures.MooreRootsBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A scalar estimate for the shifted determinant uses a single
quadratic weight on the whole spectrum. -/

namespace MooreGap.Price
open Real Roots
noncomputable section

def L (r : ℝ) := log r + 10
def C := 4 * exp 12

theorem C_one : 1 ≤ C := by
  unfold C
  linarith only [add_one_le_exp 12]

theorem L_bounds {r : ℝ} (hr : 20 ≤ r) : 2 ≤ L r ∧ L r ≤ r := by
  have one : 1 ≤ r := by linarith
  have low := log_nonneg one
  have up := log_le_sub_one_of_pos (by positivity : 0 < r/2)
  rw [log_div (by positivity) (by norm_num)] at up
  unfold L
  constructor
  · linarith
  linarith only [hr,up,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cubic (r x : ℝ) :
    F (r^2) 3 x = x*(x^2-2*r^2) + (x^2-r^2) := by
  norm_num [F,P]
  ring

theorem shift (r x : ℝ) :
    (2*x+1)*(x^2+x/2-2*r^2-1/4) = 2 * F (r^2) 3 x - 1/4 := by
  rw [cubic]
  ring

end
end MooreGap.Price
