import Conjectures.UlamManyPower
import Conjectures.UlamManyProfile

/-! Throughout the middle window, n^b overcomes the loss from the alignment parameter and all constant factors in the pair alignment. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem boost_margin (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, 0 < m → Window k n m →
      23328*(s m*log n) ≤ (m:ℝ)*p n m^(k-1)*(n:ℝ)^b k := by
  have bp := (coefficient hk).2.2
  let d := ((2*k+1:ℕ):ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop d bp).bound
    (by norm_num : (0:ℝ) < 1/23328)
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    lim.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with n tail hl hn
  intro m hm win
  have pn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pl : 0 < log n := by linarith
  have left : (log n)^d ≤ (1/23328:ℝ)*(n:ℝ)^b k := by
    simpa only [Real.norm_of_nonneg (rpow_nonneg pl.le _),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)] using tail
  have low := (win.alignment hk pn hl hm).1
  rw [rpow_neg pl.le,show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; rfl,rpow_natCast] at low
  have est : 23328*log n ≤ μ k n m*(n:ℝ)^b k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low (by positivity))
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    dsimp only [d] at left
    rw [rpow_natCast,pow_succ] at left
    linarith only [left]
  have ps := s_pos hm
  have iden : s m*μ k n m = m*p n m^(k-1) := by
    rw [μ,← mul_assoc,← pow_succ',cube]
  rw [← iden]
  linarith only [mul_le_mul_of_nonneg_left est ps.le]

end
end Ulam.Many
