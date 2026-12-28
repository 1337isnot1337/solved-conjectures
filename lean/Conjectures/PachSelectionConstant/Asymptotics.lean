import Conjectures.PachSelectionConstant.Lower
import Conjectures.PachSelectionConstant.Upper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotics of the two bounds

`tendsto_lowerBound` says that the constant of Theorem 1 is `e^(-(2 + o(1)) d ln d)`, and
`tendsto_upperBound` says that the bound of `IsPachConstant.le` is `e^(-(1/2 - o(1)) d ln d)`.
-/

namespace PachSelectionConstant

open Filter Topology

/-- The explicit upper bound `e^(6 d) (π ln (d + 1) / d)^(d / 2)`. -/
noncomputable def upperBound (d : ℕ) : ℝ :=
  Real.exp (6 * d) * √(Real.pi * (Real.log (d + 1) / d)) ^ d

theorem tendsto_log_nat : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_const_div_log (c : ℝ) : Tendsto (fun d : ℕ => c / Real.log d) atTop (𝓝 0) :=
  tendsto_log_nat.const_div_atTop c

/-- `ln (d + 1) - ln d → 0`. -/
theorem tendsto_log_succ_sub :
    Tendsto (fun d : ℕ => Real.log (d + 1) - Real.log d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => Real.log (1 + 1 / (d : ℝ))) atTop (𝓝 (Real.log (1 + 0))) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).log (by norm_num)
  rw [add_zero, Real.log_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.log_div (by positivity) hd'.ne']
  congr 1
  field_simp

theorem tendsto_log_succ_div :
    Tendsto (fun d : ℕ => Real.log (d + 1) / Real.log d) atTop (𝓝 1) := by
  have h1 := (tendsto_log_succ_sub.div_atTop tendsto_log_nat).const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with d hd
  field_simp
  ring

theorem tendsto_loglog_div :
    Tendsto (fun d : ℕ => Real.log (Real.log (d + 1)) / Real.log d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => Real.log ((d : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (h2.comp h1).mul tendsto_log_succ_div
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with d hd
  simp only [Function.comp]
  field_simp

theorem tendsto_log_quadratic :
    Tendsto (fun d : ℕ => Real.log (1 + 40 * ((d : ℝ) + 1) ^ 2) / Real.log d) atTop (𝓝 2) := by
  have h0 : Tendsto (fun d : ℕ => ((d : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun d : ℕ => Real.log (40 + (((d : ℝ) + 1) ^ 2)⁻¹)) atTop
      (𝓝 (Real.log (40 + 0))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop two_ne_zero).comp h0).inv_tendsto_atTop).log
      (by norm_num)
  have h2 := (h1.div_atTop tendsto_log_nat).add (tendsto_log_succ_div.const_mul 2)
  rw [zero_add, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards with d
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [mul_div_assoc', ← add_div]
  congr 1
  have e : 1 + 40 * ((d : ℝ) + 1) ^ 2 = (40 + (((d : ℝ) + 1) ^ 2)⁻¹) * ((d : ℝ) + 1) ^ 2 := by
    field_simp; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

/-- The bound of Theorem 1 is `e^(-(2 + o(1)) d ln d)`. -/
theorem tendsto_lowerBound :
    Tendsto (fun d : ℕ => Real.log (1 / lowerBound d) / (d * Real.log d)) atTop (𝓝 2) := by
  have hinv : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 := ((((tendsto_const_div_log 1).mul (hinv.const_add 1)).add
    ((tendsto_const_div_log (Real.log 8)).mul hinv)).add
    ((tendsto_log_succ_div.const_mul 2).mul hinv)).add
    (tendsto_log_quadratic.mul (hinv.const_add 1))
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with d hd hlog
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : Real.log (1 / lowerBound d) = (d + 1) + (Real.log 8 + 2 * Real.log (d + 1)) +
      (d + 1) * Real.log (1 + 40 * ((d : ℝ) + 1) ^ 2) := by
    rw [one_div, Real.log_inv, lowerBound, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [e]
  field_simp
  ring

theorem upperBound_pos {d : ℕ} (hd : 1 ≤ d) : 0 < upperBound d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
  have := Real.pi_pos
  unfold upperBound
  positivity

/-- The bound of `IsPachConstant.le` is `e^(-(1/2 - o(1)) d ln d)`. -/
theorem tendsto_upperBound :
    Tendsto (fun d : ℕ => Real.log (1 / upperBound d) / (d * Real.log d)) atTop (𝓝 (1 / 2)) := by
  have h1 := ((tendsto_const_div_log (-6 - Real.log Real.pi / 2)).sub
    (tendsto_loglog_div.const_mul (1 / 2))).add_const (1 / 2)
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with d hd hlog
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog1 : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
  have hpi := Real.pi_pos
  have e : Real.log (1 / upperBound d) = -(6 * d) - d * ((Real.log Real.pi +
      (Real.log (Real.log (d + 1)) - Real.log d)) / 2) := by
    rw [one_div, Real.log_inv, upperBound, Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  rw [e]
  field_simp
  ring

end PachSelectionConstant
