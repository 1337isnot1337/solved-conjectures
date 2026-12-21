import Conjectures.MooreApproxTransfer
import Conjectures.MooreRootsStep

/-! Converting approximations to traces of squares to approximations of
each doubled cosine. -/

namespace MooreGap.Approx
open Finset Filter Roots
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {z : ℕ → ℕ} {V : Set (Fin k → ℚ)}

theorem weight_dot (v : Fin k → ℚ)
    (hg : Good u z (∑ i, (v i:ℝ) * alpha i ^ 2)) :
    Good u z (∑ i, (v i:ℝ) * weight i) := by
  let d : ℚ := 2*((k:ℚ)+1)
  have cast : (d:ℝ) = 2*((k:ℝ)+1) := by simp [d]
  have pos : (d:ℝ) ≠ 0 := by rw [cast]; positivity
  have eq : (∑ i, (v i:ℝ) * weight i) =
      ((d⁻¹:ℚ):ℝ) * (((4 * ∑ i, v i : ℚ):ℝ) - ∑ i, (v i:ℝ) * alpha i ^ 2) := by
    rw [Rat.cast_inv,← div_eq_inv_mul,eq_div_iff pos,mul_comm _ (d:ℝ),cast]
    push_cast
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,weight_cos]
    ring
  rw [eq]
  exact ((Good.rat u z (4 * ∑ i, v i)).sub hg).mul _

theorem good_alpha
    (hc : weight ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) '' V))
    (hg : ∀ v ∈ V, Good u z (∑ i, (v i:ℝ) * alpha i ^ 2)) :
    ∀ i : Fin k, Good u z (alpha i ^ 2 - 2) := by
  intro i
  have good := transfer hc (fun v hv => weight_dot v (hg v hv)) i
  have h := (Good.rat u z 2).sub (good.mul (2*((k:ℚ)+1)))
  push_cast at h
  rwa [weight_cos,show 2 - (4 - alpha i ^ 2) = alpha i ^ 2 - 2 by ring] at h

end
end MooreGap.Approx
