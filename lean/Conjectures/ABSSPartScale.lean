import Conjectures.ABSSPartTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ABSS
open ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section



open Filter Real

theorem initial_numeric {d B q : ℝ} (hd : 576 ≤ d) (hb : 1 ≤ B)
    (hi : B ≤ d^6) (s : 80*log d ≤ q*B) :
    8*(2*B+1)*((2*B+1)*(2*B*d))*risk q B ≤ 1 := by
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  have expb : exp (-(q*B)/4) ≤ (d^20)⁻¹ := by
    rw [← exp_log (show 0 < d^20 by positivity),← exp_neg,log_pow,exp_le_exp]
    norm_num
    linarith only [s]
  have c : 2*B+1 ≤ 3*d^6 := by linarith
  unfold risk
  calc
    _ ≤ 8*(3*d^6)*((3*d^6)*(2*d^6*d))*(4*(d^20)⁻¹) := by gcongr
    _ = 576/d := by field_simp; ring
    _ ≤ 1 := (div_le_one dp).mpr hd

theorem initial_room {a : ℝ} (ha : 0 < a) :
    ∀ᶠ d : ℝ in atTop, ∀ {B : ℝ}, d^(1.45:ℝ) ≤ B → B ≤ d^6 →
      8*(2*B+1)*((2*B+1)*(2*B*d))*risk (a*log d/d) B ≤ 1 := by
  filter_upwards [eventually_ge_atTop (576 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.45)).eventually_ge_atTop (80/a)]
    with d hd power
  intro B lo hi
  have one : 1 ≤ d := by linarith
  have dp : 0 < d := by linarith
  have hb := (one_le_rpow one (by norm_num : (0:ℝ) ≤ 1.45)).trans lo
  apply initial_numeric hd hb hi
  have r : 80 * d ≤ a * B := by
    calc
      _ ≤ (a*d^(0.45:ℝ))*d :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp power) dp.le
      _ = a*d^(1.45:ℝ) := by rw [mul_assoc,← rpow_add_one dp.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left lo ha.le
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  linarith only [mul_le_mul_of_nonneg_right r (log_nonneg one)]

theorem initial_scale : ∀ᶠ d : ℝ in atTop, ∀ {B : ℝ}, d^(1.45:ℝ) ≤ B → B ≤ d^6 →
    8*(2*B+1)*((2*B+1)*(2*B*d))*risk (((10:ℝ)^12)⁻¹*log d/d) B ≤ 1 :=
  initial_room (by positivity)
end
end ABSS
