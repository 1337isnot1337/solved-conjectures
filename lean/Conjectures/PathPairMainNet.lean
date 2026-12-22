import Conjectures.PathPairMainRates

/-! The price grid contains one price per resource. Its logarithmic size
is smaller than the available concentration exponent. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ) (g : Net n b Q d m W σ)
include h c g

theorem work : ((2*b+d+1:ℝ)*W)*u^2*u ≤ 5*r*(n:ℝ) := by
  have pu := h.pu
  have pD := h.pD
  have small : (2*b+d+1:ℝ) ≤ 5*D n := by
    have bp := (h.one.trans (group_min h c))
    linarith only [small_group h c,height h g,le_mul_of_one_le_right (Nat.cast_nonneg b) bp,
      h.one.trans h.leD,Nat.cast_nonneg (α:=ℝ) b]
  have gain : u^15 ≤ (b:ℝ)^2 := by
    refine (pow_le_pow_right₀ h.one (by decide : 15 ≤ 16)).trans ?_
    simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) c.group 2
  calc
    _ ≤ (5*(r*u^12)*W)*u^2*u := by
      have : (2*b+d+1:ℝ) ≤ 5*(r*u^12) :=
        small.trans (mul_le_mul_of_nonneg_left c.list (by norm_num))
      gcongr
    _ = 5*(r:ℝ)*(u^15*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right gain (Nat.cast_nonneg W)).trans (words h g)) (by positivity)

theorem bits : log 12 + (2*b+d+1:ℝ)*W*log ((b:ℝ)^2+1) + n*log 2 ≤
    Price.ν δ*r*δ*n := by
  have pu := h.pu
  have pn : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have twelve : log 12 ≤ 11*n := by
    linarith only [pn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have two : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_right _ pu
  linarith only [work h c g,mul_le_mul_of_nonneg_right twelve pu.le,
    mul_le_mul_of_nonneg_right (grid h c) (show 0 ≤ (2*b+d+1:ℝ)*W*u by positivity),
    mul_le_mul_of_nonneg_right two (show 0 ≤ (n:ℝ)*u by positivity),
    mul_le_mul_of_nonneg_right h.budget (show 0 ≤ (r:ℝ)*n by positivity),
    mul_le_mul_of_nonneg_right (list_min h c) (Nat.cast_nonneg n),
    show 0 ≤ (r:ℝ)*n by positivity]

theorem union_cap : 3*((↑(b^2):ℝ)+1)^((2*b+d+1)*W)*2^n *
    exp (-(Price.ν δ)*r*δ*n) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  rw [show 3*((↑(b^2):ℝ)+1)^((2*b+d+1)*W)*2^n*exp (-(Price.ν δ)*r*δ*n)*4 =
      12*((↑(b^2):ℝ)+1)^((2*b+d+1)*W)*2^n*exp (-(Price.ν δ)*r*δ*n) by ring]
  rw [← log_le_log_iff (by positivity) (by positivity), log_one,
    log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [bits h c g]

end
end PathPair.Tuning
