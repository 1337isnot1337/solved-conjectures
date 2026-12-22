import Conjectures.UlamOddBinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

/-- At the upper threshold, the gain in the power of n is d after raising
the size estimate to the r-th power. -/
def Margin (d n : ℕ) : Prop :=
  (factor d)^(arity d)*(2*(loss (d+1):ℝ))^(4*d+1)*(log n)^(arity d) ≤ (n:ℝ)^d

theorem margin (hd : 2 ≤ d) : ∀ᶠ n : ℕ in atTop, Margin d n := by
  have hp := loss_pos (d+1)
  have hc : 0 < (factor d)^(arity d)*(2*(loss (d+1):ℝ))^(4*d+1) := by
    unfold factor
    positivity
  have h := (isLittleO_log_rpow_rpow_atTop (arity d:ℝ)
    (by exact_mod_cast (show 0 < d by omega) : (0:ℝ)<d)).bound (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with n hn hn'
  have hl := log_pos (by exact_mod_cast hn' : 1 < (n:ℝ))
  rw [Margin,← le_inv_mul_iff₀ hc]
  simpa only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le (arity d)),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) d)] using hn

theorem large_space (hn : 0 < n) (hl : 1 ≤ log n)
    (size : 2*arity d ≤ n) (cost : Margin d n)
    (large : (n-d).choose (d+1) < 2*m)
    (hs : (s:ℝ)^(arity d) ≤ (factor d)^(arity d)*m) :
    (s:ℝ)*log n ≤ (m:ℝ)^2/n^(arity d) := by
  have b := volume (h := d) (q := d+1) (n := n) (by unfold arity at size; omega)
  have e : (n:ℝ)^(d+1) ≤ 2*(loss (d+1):ℝ)*m := by
    exact_mod_cast b.trans ((Nat.mul_le_mul_left _ large.le).trans_eq (by ring))
  have r : arity d ≠ 0 := by unfold arity; omega
  have l : 0 < log n := by linarith
  unfold Margin at cost
  have h := mul_le_mul_of_nonneg_right cost ((pow_nonneg (Nat.cast_nonneg n) (arity d*arity d)))
  rw [← pow_add,show d+arity d*arity d = (d+1)*(4*d+1) by unfold arity; ring,
    pow_mul (n:ℝ) (d+1)] at h
  have j := h.trans (pow_le_pow_left₀ (by positivity) e (4*d+1))
  rw [mul_pow (2*(loss (d+1):ℝ)) (m:ℝ)] at j
  have v : 0 < (2*(loss (d+1):ℝ))^(4*d+1) := by
    have p := loss_pos (d+1)
    positivity
  have u : (factor d)^(arity d)*(log n)^(arity d)*(n:ℝ)^(arity d*arity d) ≤ (m:ℝ)^(4*d+1) := by
    apply le_of_mul_le_mul_left _ v
    linarith only [j]
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^(arity d))]
  apply le_of_pow_le_pow_left₀ r (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 2*arity d = 4*d+1+1 by unfold arity; omega,
    pow_succ (m:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (log n)^(arity d)*(n:ℝ)^(arity d*arity d)
      by positivity)]

end
end Ulam.Odd.Construction
