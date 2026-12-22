import Conjectures.UlamMomentNumbers

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem absorb_log (d : ℕ) {C x : ℝ} (hc : 0 < C) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, C*(log n)^d ≤ (n:ℝ)^x := by
  have h := (isLittleO_log_rpow_rpow_atTop (d:ℝ) hx).bound (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with n hn hn'
  have x1 : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hl := log_pos x1
  rw [← le_inv_mul_iff₀ hc]
  simpa only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le d),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) x)] using hn

structure Slack (k n : ℕ) : Prop where
  big : 1 < (n:ℝ)
  log_ge : 1 ≤ log n
  source : (4*(k:ℝ)*20^2*3*1000000)*(log n)^4 ≤ (n:ℝ)^(1/4:ℝ)
  target : (4*(k:ℝ)*20^2*1000000)*(log n)^2 ≤ (n:ℝ)^(1/8:ℝ)
  length : 8*20^2*(log n)^2 ≤ (n:ℝ)
  beta : 4*1000000 ≤ (n:ℝ)^(4*a k/5-b k)
  gamma : 4*1000000^2 ≤ (n:ℝ)^(a k/2-b k)
  U : (1000000^(k-1)*1000000)*(log n)^(2*k+1) ≤ (n:ℝ)^(a k/6)
  V : ((3*1000000^(k-1))^2*1000000^2)*(log n)^(2*k+4) ≤ (n:ℝ)^(a k/3)

theorem eventually_slack (hk : 4 ≤ k) : ∀ᶠ n : ℕ in atTop, Slack k n := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨ha,_,_,hb,_⟩ := exponents hk
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,lim.eventually (eventually_ge_atTop 1),
    absorb_log 4 (show (0:ℝ) < 4*k*20^2*3*1000000 by positivity)
      (show (0:ℝ) < 1/4 by norm_num),
    absorb_log 2 (show (0:ℝ) < 4*k*20^2*1000000 by positivity)
      (show (0:ℝ) < 1/8 by norm_num),
    absorb_log 2 (show (0:ℝ) < 8*20^2 by norm_num) (show (0:ℝ) < 1 by norm_num),
    absorb_log 0 (show (0:ℝ) < 4*1000000 by norm_num)
      (show 0 < 4*a k/5-b k by linarith),
    absorb_log 0 (show (0:ℝ) < 4*1000000^2 by norm_num)
      (show 0 < a k/2-b k by linarith),
    absorb_log (2*k+1) (show (0:ℝ) < 1000000^(k-1)*1000000 by positivity)
      (show 0 < a k/6 by positivity),
    absorb_log (2*k+4) (show (0:ℝ) < (3*1000000^(k-1))^2*1000000^2 by positivity)
      (show 0 < a k/3 by positivity)] with n hn l s t r b g u v
  rw [pow_zero,mul_one] at b g
  rw [rpow_one] at r
  exact ⟨by exact_mod_cast hn,l,s,t,r,b,g,u,v⟩

end
end Ulam.Moment
