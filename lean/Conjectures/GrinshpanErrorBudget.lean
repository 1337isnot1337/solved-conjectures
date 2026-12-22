import Conjectures.GrinshpanDeficits

/-!
# Explicit budgets for the three third-difference arguments

The real-part estimate for the centered transport replaces the moving-pole
term 2C_N. With the elementary convolution bounds the errors in the
quadratic, cubic and linear arguments are at most 13m/2−10,
7m−10 and 15m/2−13, respectively.
-/

namespace Grinshpan.Linear
open Flow Flow.Generating Flow.Milin
noncomputable section

variable {F : ℝ → Series} {z r : ℂ} {m : ℕ} {D : ℝ}

theorem quadratic_scale (hm : 5 ≤ m) (hd : 0 ≤ D) (ht : D*((m:ℝ)^2-1) ≤ 12) :
    Real.sqrt D * m ≤ 4 := by
  have hx : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hu : D ≤ 1/2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left
      (show 24 ≤ (m:ℝ)^2-1 by nlinarith) hd]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hd]
  linarith only [ht,hu]

theorem cubic_scale (hm : 6 ≤ m) (hd : 0 ≤ D) (ht : D*((m:ℝ)^2-4) ≤ 20) :
    Real.sqrt D * m ≤ 5 := by
  have hx : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hu : D ≤ 5/8 := by
    linarith only [ht,mul_le_mul_of_nonneg_left
      (show 32 ≤ (m:ℝ)^2-4 by nlinarith) hd]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hd]
  linarith only [ht,hu]

theorem linear_scale (hd : 0 ≤ D) (ht : D*((m:ℝ)+17)*(m+1) ≤ 36) :
    Real.sqrt D * m ≤ 6 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hd]
  linarith only [ht,hd,mul_nonneg hd (Nat.cast_nonneg (α := ℝ) m)]

variable (h : DirectFlow F) (hr : ‖r‖ = 1)
    (he : r*PowerSeries.coeff 2 (F 0) = (‖PowerSeries.coeff 2 (F 0)‖:ℂ)) (hz : ‖z‖ = 1)
include h hr he hz

theorem quadratic_budget (hm : 5 ≤ m) (ht : delta (F 0)*((m:ℝ)^2-1) ≤ 12) :
    debt (F 0) r z m ≤ 13/4*debt (F 0) r z (m-1) + debt (F 0) r z (m-3) +
      (13/2*(m:ℝ)-10)*delta (F 0) := by
  have hf := direct_major h
  have hs := quadratic_scale hm (delta_nonneg hf) ht
  have hh := (abs_le.mp (third_control h hr he hz hm (le_refl (m-1)) (by omega)
    (by norm_num : (1:ℝ)/10 ≤ 1/4) hs)).2
  rw [Nat.cast_sub (by omega),Nat.cast_one,third] at hh
  linarith only [hh,debt_nonneg hf hr hz (m-2)]

theorem cubic_budget (hm : 6 ≤ m) (ht : delta (F 0)*((m:ℝ)^2-4) ≤ 20) :
    debt (F 0) r z (m-1) ≤ debt (F 0) r z m / 2 + debt (F 0) r z (m-2) +
      (7*(m:ℝ)-10)/3*delta (F 0) := by
  have hf := direct_major h
  have hs := cubic_scale hm (delta_nonneg hf) ht
  have hh := (abs_le.mp (third_control h hr he hz (show 5 ≤ m by omega)
    (show m-1 ≤ m by omega) (by omega) (by norm_num : (1:ℝ)/10 ≤ 1/2) hs)).1
  rw [third] at hh
  linarith only [hh,debt_nonneg hf hr hz (m-3)]

theorem linear_budget (hm : 5 ≤ m) (hs : Real.sqrt (delta (F 0)) * m ≤ 6) :
    debt (F 0) r z m ≤ 31/10*debt (F 0) r z (m-1) - 3*debt (F 0) r z (m-2) +
      debt (F 0) r z (m-3) + (15/2*(m:ℝ)-13)*delta (F 0) := by
  have hh := (abs_le.mp (third_control h hr he hz hm (le_refl (m-1)) (by omega)
    (le_refl ((1:ℝ)/10)) hs)).2
  rw [Nat.cast_sub (by omega),Nat.cast_one,third] at hh
  linarith only [hh]

end
end Grinshpan.Linear
