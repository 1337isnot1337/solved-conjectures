import Conjectures.CageLogSeries
import Conjectures.CageLogSquare
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MooreGap.Cage.Log
open Roots
noncomputable section

theorem scalar {F y t : ℝ} (hf : 0 < F) (hy : y ≠ 0)
    (ht : -Real.log F ≤ t + 1/50) :
    Real.log |y| ≤ (F*y^2/2 - 28/100 + t) / 2 := by
  have hs := Real.log_le_sub_one_of_pos (show 0 < F*y^2/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hf.ne' (by positivity),
    Real.log_pow, ← Real.log_abs y] at hs
  push_cast at hs
  linarith [Real.log_two_lt_d9]

theorem upper {x : ℝ} (hx : |x| ≤ 2) (hne : p 256 x ≠ 0) :
    Real.log |p 256 x| ≤ price (evenAt x) := by
  have h : evenAt x 0 = 1 := rfl
  rw [price,main_eq,h,mul_one]
  exact scalar (factor_pos hx) hne (approx hx)

end
end MooreGap.Cage.Log
