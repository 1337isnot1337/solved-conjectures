import Conjectures.PathPairMainRoom

/-! Access-port loads, trimming and the error from dropping overloaded
resources. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ) (g : Net n b Q d m W σ)
include h c g

theorem port_loss : 16*(b:ℝ)*W ≤ δ*n := by
  have large : 16 ≤ δ*b := le_trans (by norm_num : (16:ℝ) ≤ 100)
    (h.cut.trans (mul_le_mul_of_nonneg_left (group_min h c) h.loss.le))
  apply le_of_mul_le_mul_right _ (pb h c)
  linarith only [mul_le_mul_of_nonneg_left (words h g)
    (mul_nonneg h.loss.le (Nat.cast_nonneg b)),
    mul_le_mul_of_nonneg_right large (show 0 ≤ (b:ℝ)^2*W by positivity)]

theorem mean : 8*(n:ℝ)*r ≤ J*(↑(b*W):ℝ) := by
  have size : (n:ℝ) ≤ 2*(b:ℝ)^2*W := by
    linarith only [g.size,mul_nonneg h.slack.le (Nat.cast_nonneg n)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right ((access h c).trans c.cutoff)
      (show 0 ≤ (b:ℝ)*W by positivity)]

theorem trim : 2*(↑(b*W):ℝ)*exp (-(J:ℝ)/4) ≤ δ*n/8 := by
  push_cast
  have le := exp_le_one_iff.mpr (show -(J:ℝ)/4 ≤ 0 by
    linarith [Nat.cast_nonneg (α:=ℝ) J])
  linarith only [port_loss h c g,mul_le_mul_of_nonneg_left le
    (show 0 ≤ (b:ℝ)*W by positivity)]

omit c in
theorem height : (d:ℝ) ≤ 2*D n :=
  g.height.trans (mul_le_mul_of_nonneg_right (by linarith [h.small]) h.pD.le)

theorem error : 8*(W:ℝ)*b+8*δ*n+2*((d:ℝ)+3)*b^2*W*exp (-(t*κ)*b) ≤ 10*δ*n := by
  have pD := h.pD
  have pd := h.loss
  have large := h.large.trans h.leD
  have le : exp (-(t*κ)*b) ≤ exp (-(t*κ)*u) := exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left (group_min h c) h.live.le])
  have cost : 2*((d:ℝ)+3)*exp (-(t*κ)*b) ≤ δ :=
    (mul_le_mul (by linarith [height h g]) le (by positivity) (by positivity)).trans h.rare
  have bound := mul_le_mul cost (words h g) (by positivity) pd.le
  linarith only [bound,port_loss h c g,mul_nonneg pd.le (Nat.cast_nonneg n)]

end
end PathPair.Tuning
