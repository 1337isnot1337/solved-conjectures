import Conjectures.PathPairMainCounts

/-! The access load fits inside the cutoff, and both access contributions
to the maximum degree are small. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ)
include h c

theorem group_min : u ≤ (b:ℝ) :=
  le_trans (by simpa using (pow_le_pow_right₀ h.one (by decide : 1 ≤ 8))) c.group

theorem pb : 0 < (b:ℝ) := h.pu.trans_le (group_min h c)

theorem small_group : 10*(b:ℝ)^2 ≤ D n := by
  calc
    _ ≤ 10*(2*u^8)^2 := by gcongr; exact c.top
    _ ≤ u^17 := by
      linarith only [mul_le_mul_of_nonneg_right
        (show 40 ≤ u by linarith [h.large]) (show 0 ≤ u^16 by positivity)]
    _ ≤ D n := h.pow (by decide)

theorem long_list : u^21 ≤ (r:ℝ) := by
  have pu := h.pu
  apply le_of_mul_le_mul_right _ (show 0 < u^12 by positivity)
  rw [← pow_add]
  exact (h.pow (by decide)).trans c.list

theorem list_min : u ≤ (r:ℝ) :=
  le_trans (by simpa using (pow_le_pow_right₀ h.one (by decide : 1 ≤ 21))) (long_list h c)

theorem access : 16*b*(r:ℝ) ≤ σ*D n := by
  have pu := h.pu
  have pD := h.pD
  have ps := h.slack
  have wide : 64 ≤ σ*u^4 := le_trans (by linarith [h.width] : 64 ≤ σ*u)
    (mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ h.one (by decide : 1 ≤ 4))) ps.le)
  apply le_of_mul_le_mul_right _ (show 0 < u^12 by positivity)
  calc
    _ = 16*(b:ℝ)*(r*u^12) := by ring
    _ ≤ 16*(2*u^8)*(2*D n) :=
      mul_le_mul (by gcongr; exact c.top) c.bound (by positivity) (by positivity)
    _ ≤ σ*D n*u^12 := by
      linarith only [mul_le_mul_of_nonneg_right wide (show 0 ≤ D n*u^8 by positivity)]

theorem degree : (2*b*(Q:ℝ)+2*r+2*J) ≤ (1+14*σ)*D n := by
  have b1 := h.one.trans (group_min h c)
  have r1 := h.one.trans (list_min h c)
  have w : 100 ≤ σ*D n := h.width.trans (mul_le_mul_of_nonneg_left h.leD h.slack.le)
  linarith only [w,c.ceil,c.upper,access h c,
    le_mul_of_one_le_left (Nat.cast_nonneg r) b1,le_mul_of_one_le_right (Nat.cast_nonneg b) r1]

end
end PathPair.Tuning
