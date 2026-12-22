import Conjectures.TripleDensePrice

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Filter Real

theorem dense_growth (t : ℕ) :
    ∀ᶠ D : ℕ in atTop, 2 ≤ (D:ℝ) ∧ 100*t ≤ (D:ℝ)^(0.005:ℝ) ∧
      log ((D:ℝ)+2) ≤ (D:ℝ)^(0.005:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.005)).const_mul_left (2:ℝ)
  suffices hh : ∀ᶠ D : ℝ in atTop, 2 ≤ D ∧ 100*t ≤ D^(0.005:ℝ) ∧
      log (D+2) ≤ D^(0.005:ℝ) from (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.005)).eventually_ge_atTop (100*t:ℝ),
    h.eventuallyLE] with D hd big log
  have dp : 0 < D := by linarith
  refine ⟨hd,big,?_⟩
  calc
    _ ≤ Real.log (D*D) := Real.log_le_log (by positivity) (by nlinarith)
    _ = 2*Real.log D := by rw [log_mul dp.ne' dp.ne']; ring
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg
        (show 0 ≤ (2:ℝ)*Real.log D from mul_nonneg (by norm_num)
          (log_nonneg (by linarith))),abs_of_nonneg (show 0 ≤ D^(0.005:ℝ) by positivity)]
        using log

theorem dense_power {n D d : ℝ} (base : 2 ≤ D) (dp : 0 < d)
    (price : log (D+2) ≤ D^(0.005:ℝ))
    (size : D+1+D*d/log (D+2) ≤ n) (high : n < D^(1.45:ℝ)) :
    D ≤ n ∧ (n^(0.005:ℝ))^136*d ≤ n-D := by
  have hp : 0 < D := by linarith
  have hl : 0 < log (D+2) := log_pos (by linarith)
  have low : D ≤ n := by linarith only [size, show 0 ≤ D*d/log (D+2) by positivity]
  have hn := hp.trans_le low
  have one : 1 ≤ D := by linarith
  have degree : (n^(0.005:ℝ))^137 ≤ D := by
    calc
      _ ≤ ((D^(1.45:ℝ))^(0.005:ℝ))^137 := by gcongr
      _ ≤ _ := by
        rw [← rpow_mul hp.le,← rpow_mul_natCast hp.le]
        exact (rpow_le_rpow_of_exponent_le one (by norm_num :
          (1.45:ℝ)*0.005*(137:ℕ) ≤ 1)).trans_eq (rpow_one D)
  refine ⟨low,?_⟩
  apply le_trans _ (show D*d/log (D+2) ≤ n-D by linarith)
  rw [le_div_iff₀ hl]
  have hlog := price.trans (rpow_le_rpow hp.le low (by norm_num : (0:ℝ) ≤ 0.005))
  calc
    _ ≤ (n^(0.005:ℝ))^136*d*n^(0.005:ℝ) := by gcongr
    _ = (n^(0.005:ℝ))^137*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right degree dp.le
end
end PackingBoundedCodegree
