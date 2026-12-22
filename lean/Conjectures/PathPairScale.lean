import Conjectures.PathPairDefs

/-! Elementary comparisons for D = log n / log log n and its powers. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real

private theorem logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem D_tendsto : Tendsto D atTop atTop := by
  refine ((tendsto_exp_div_rpow_atTop 1).comp (tendsto_log_atTop.comp logs)).congr' ?_
  filter_upwards [logs.eventually (eventually_gt_atTop 0)] with n pos
  change exp (log (log n)) / log (log n)^(1:ℝ) = D n
  rw [D,exp_log pos,rpow_one]

theorem D_le_log : ∀ᶠ n : ℕ in atTop, D n ≤ log n := by
  filter_upwards [logs.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp logs).eventually (eventually_ge_atTop 1)] with n pos big
  exact div_le_self pos.le big

private theorem log_power {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, log x ^ a ≤ x ^ b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hb).eventuallyLE,
    eventually_ge_atTop 1] with x h big
  have l := log_nonneg big
  simpa only [Real.norm_of_nonneg (show 0 ≤ log x ^ a by positivity),
    Real.norm_of_nonneg (show 0 ≤ x ^ b by positivity)] using h

theorem log_le_D {σ : ℝ} (pos : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, log n ≤ D n ^ (1+σ) := by
  filter_upwards [logs.eventually (log_power (a:=1+σ) pos),
    logs.eventually (eventually_gt_atTop 1)] with n h one
  have pl : 0 < log n := zero_lt_one.trans one
  have pll := log_pos one
  rw [D,div_rpow pl.le pll.le,le_div_iff₀ (by positivity),
    rpow_add pl 1 σ,rpow_one]
  exact mul_le_mul_of_nonneg_left h pl.le

theorem D_pow_le {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, D n ^ a ≤ (n:ℝ)^b := by
  filter_upwards [D_le_log,D_tendsto.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (log_power (a:=a) hb),
    eventually_ge_atTop 1] with n le one h hn
  rcases le_total 0 a with pos|neg
  · exact (rpow_le_rpow (zero_le_one.trans one) le pos).trans h
  · exact (rpow_le_one_of_one_le_of_nonpos one neg).trans
      (one_le_rpow (by exact_mod_cast hn) hb.le)

end
end PathPair
