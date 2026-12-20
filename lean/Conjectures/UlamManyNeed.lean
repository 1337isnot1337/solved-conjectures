import Conjectures.UlamManyMiddle
import Conjectures.UlamCompare

/-! For k ≥ 4 the k-system rate absorbs the cost of the star and dense-piece estimates at the lower transition. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem dominate (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(3/2:ℝ) ≤ rate k n := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ) < 1/10)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 1]
    with n hl hn
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have pl := log_pos nn
  have sq : log n ≤ (n:ℝ)^(1/10:ℝ) := by
    simpa only [rpow_one,one_mul,Real.norm_of_nonneg pl.le,
      Real.norm_of_nonneg (rpow_nonneg pn.le _)] using hl
  have limit : (n:ℝ)^(19/10:ℝ) ≤ (n:ℝ)^2/log n := by
    rw [le_div_iff₀ pl]
    exact (mul_le_mul_of_nonneg_left sq (by positivity)).trans_eq
      (by rw [← rpow_add pn]; norm_num)
  have kn : (4:ℝ) ≤ k := by exact_mod_cast hk
  have positive : 0 < 3*(k:ℝ)-1 := by linarith
  let d := 3*((k:ℝ)-1)/(3*k-1)
  have gd : 9/11 ≤ d := (div_le_div_iff₀ (by norm_num) positive).mpr (by linarith)
  have pd : 0 < d := by linarith
  simp only [rate,show k ≠ 2 by omega,show k ≠ 3 by omega,↓reduceIte]
  refine le_trans ?_ (rpow_le_rpow (by positivity) limit pd.le)
  rw [← rpow_mul pn.le]
  exact rpow_le_rpow_of_exponent_le nn.le (by linarith)

theorem need_mono {x y M T : ℝ} (hx : 0 ≤ x) (hm : 0 < M)
    (hp : 0 < y) (le : y ≤ T) : need x M T ≤ need x M y := by
  unfold need
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx hp le) (by positivity)

theorem star_pay (hm : 0 < m) (hn : 1 < (n:ℝ)) (small : m ≤ n^2)
    (rate_le : (n:ℝ)^(3/2:ℝ) ≤ rate k n) :
    need m ((n:ℝ)^2) (rate k n) ≤ sqrt ((m:ℝ)/n) := by
  have pn : 0 < (n:ℝ) := by linarith
  exact (need_mono (Nat.cast_nonneg _) (by positivity) (by positivity) rate_le).trans
    (star_cost (by positivity) pn (by exact_mod_cast small))

theorem first_pay (hm : 0 < m) (hn : 1 < (n:ℝ)) (large : n^2 ≤ m)
    (rate_le : (n:ℝ)^(3/2:ℝ) ≤ rate k n) :
    need m ((n:ℝ)^2) (rate k n) ≤ (m:ℝ)^(3/2:ℝ)/n^(5/2:ℝ) := by
  have pn : 0 < (n:ℝ) := by linarith
  exact (need_mono (Nat.cast_nonneg _) (by positivity) (by positivity) rate_le).trans
    (dense_first (by positivity) pn (by exact_mod_cast large))

end
end Ulam.Many
