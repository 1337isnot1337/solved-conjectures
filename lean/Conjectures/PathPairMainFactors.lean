import Conjectures.PathPairMainAccess
import Conjectures.PathPairProduct

/-! The rounded radix and the word-count target meet the hypotheses of
the narrow product construction. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

def target (σ : ℝ) (n b : ℕ) := (1+3*σ)*n/(2*b^2)

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ)
include h c

theorem target_range : (n:ℝ)^(1/2:ℝ) ≤ target σ n b ∧ target σ n b ≤ n := by
  have root : 0 ≤ (n:ℝ)^(1/2:ℝ) := by positivity
  have root_sq : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
    rw [← rpow_add (by exact_mod_cast h.pos : 0 < (n:ℝ)),show (1:ℝ)/2+1/2 = 1 by norm_num,
      rpow_one]
  have bp := pb h c
  have low := (small_group h c).trans h.high
  have b1 := h.one.trans (group_min h c)
  unfold target
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (b:ℝ)] :
      2*(b:ℝ)^2 ≤ (n:ℝ)^(1/2:ℝ)) root) ?_
    rw [root_sq]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [h.slack])
  · rw [div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [h.small,one_le_pow₀ b1 (n:=2)])
      (Nat.cast_nonneg _)

theorem radix_range : D n ^ (1-5*σ/4) ≤ Q ∧ (Q:ℝ) ≤ σ/8*D n := by
  have pD := h.pD
  have pu := h.pu
  have bp := pb h c
  have ps := h.slack
  constructor
  · rw [h.radix,div_le_iff₀' (by positivity)]
    have bound : 2*(b:ℝ) ≤ u^10 := by
      have a := pow_le_pow_right₀ h.one (by decide : 9 ≤ 10)
      linarith only [c.top,a,mul_le_mul_of_nonneg_right
        (show 4 ≤ u by linarith [h.large]) (show 0 ≤ u^8 by positivity)]
    exact le_trans (by linarith only [c.lower,mul_pos ps pD] :
      D n ≤ 2*b*(Q:ℝ)) (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
  · have large := h.width.trans (mul_le_mul_of_nonneg_left (group_min h c) ps.le)
    have b1 := h.one.trans (group_min h c)
    apply le_of_mul_le_mul_left _ (show 0 < 2*(b:ℝ) by positivity)
    linarith only [c.upper,mul_le_mul_of_nonneg_right large pD.le,small_group h c,
      mul_le_mul_of_nonneg_right h.small pD.le,pD,
      le_mul_of_one_le_right bp.le b1,show (0:ℝ) ≤ b by positivity]

end
end PathPair.Tuning
