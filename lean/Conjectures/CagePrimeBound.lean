import Conjectures.MooreRootsBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A uniform estimate in the shrinking neighborhoods of the 256 roots. -/

namespace MooreGap.Cage.Prime
open Roots Real Filter Topology

theorem near_lipschitz {k : ℕ} {x : ℝ} (i : Fin k) (h : |x - alpha i| ≤ 1) :
    |p k x| ≤ |x - alpha i| * 8^k := by
  have hx : |x| ≤ 4 := by
    have h' := abs_add_le (x-alpha i) (alpha i)
    rw [sub_add_cancel] at h'
    exact h'.trans ((add_le_add h (abs_alpha i)).trans (by norm_num))
  have he := delta k x (alpha i)
  rw [root,sub_zero] at he
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (slope_bound hx ((abs_alpha i).trans (by norm_num)) k) (abs_nonneg _)

private theorem decay {r s : ℝ} (hr : 0 < r) (lt : r < s) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, r^m * C ≤ s^m := by
  have hs := hr.trans lt
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr hs).le
    ((div_lt_one hs).mpr lt)).mul_const C
  rw [zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with m hm
  rw [div_pow,div_mul_eq_mul_div] at hm
  exact ((div_lt_one (pow_pos hs _)).mp hm).le

theorem near_bound {z : ℝ} (hz : 2 ≤ z) :
    ∀ᶠ m : ℕ in atTop, ∀ (x : ℝ) (i : Fin 256),
      |x - alpha i| ≤ (z^(-(4995/10000:ℝ)))^m →
      |p 256 x| ≤ z^(-(49948/100000:ℝ)*(m:ℝ)) := by
  have hz' : 1 < z := lt_of_lt_of_le (by norm_num) hz
  have pos := zero_lt_one.trans hz'
  have hr := rpow_pos_of_pos pos (-(4995/10000:ℝ))
  have lt : z^(-(4995/10000:ℝ)) < z^(-(49948/100000:ℝ)) :=
    rpow_lt_rpow_of_exponent_lt hz' (by norm_num)
  have lo : z^(-(4995/10000:ℝ)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg hz' (by norm_num)
  filter_upwards [decay hr lt (8^256)] with m hm
  intro x i hx
  rw [rpow_mul_natCast pos.le]
  exact (near_lipschitz i (hx.trans (pow_le_one₀ hr.le lo.le))).trans
    ((mul_le_mul_of_nonneg_right hx (by positivity)).trans hm)

end MooreGap.Cage.Prime
