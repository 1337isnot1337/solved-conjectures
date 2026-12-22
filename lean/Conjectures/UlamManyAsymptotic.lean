import Conjectures.UlamManyRatio

/-! Fixed powers of the logarithm are absorbed by any positive power gap. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem dominates (A : ℝ) (d : ℕ) {u v : ℝ} (gap : u < v) :
    ∀ᶠ n : ℕ in atTop, A*(log n)^d*(n:ℝ)^u ≤ (n:ℝ)^v := by
  have h := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (sub_pos.mpr gap)).bound
    (by positivity : 0 < 1/(|A|+1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 1] with n hv hn
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have pl := log_pos nn
  have bound : (log n)^d ≤ 1/(|A|+1)*(n:ℝ)^(v-u) := by
    simpa only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg pl.le _),
      Real.norm_of_nonneg (rpow_nonneg pn.le _)] using hv
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),rpow_sub pn,
    le_div_iff₀ (by positivity)] at bound
  linarith only [bound,mul_le_mul_of_nonneg_right (le_abs_self A)
    (show 0 ≤ (log n)^d*(n:ℝ)^u by positivity),
    show 0 ≤ (log n)^d*(n:ℝ)^u by positivity]

theorem log_large : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

theorem a_small (hk : 4 ≤ k) :
    a k*((k-1:ℕ):ℝ) ≤ 1/100 ∧ 2*(a k+b k)*((k-1:ℕ):ℝ) ≤ 1/50 := by
  obtain ⟨_,pb,_,_,_,small,_⟩ := margins hk
  have h : 0 ≤ b k*((k-1:ℕ):ℝ) := by positivity
  constructor <;> linarith

end
end Ulam.Many
