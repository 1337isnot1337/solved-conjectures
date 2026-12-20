import Conjectures.TripleOverlapTotal

namespace ABSS.Round
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}
    {S : State G} (A : Round S)

/-- The cost of joint strikes fits into one error allowance on each line. -/
theorem overlap_le {γ : ℝ} (pb : 0 < A.B) (d1 : 1 ≤ A.d)
    (o : 2*A.θ*A.H ≤ γ*A.d^(0.25:ℝ)) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    A.θ*A.K^2 * (∑ u ∈ S.arcs b x, A.both (cell b x u.1) u.2) ≤
      γ*A.K^2*(A.B*A.d*A.Q) := by
  have dp := zero_lt_one.trans_le d1
  have q := A.sh.q0
  have θ := A.ht
  apply (mul_le_mul_of_nonneg_left (A.total_both d1 hx)
    (mul_nonneg θ.le (sq_nonneg A.K))).trans
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos dp (0.25:ℝ))
  have e : A.d^(1.75:ℝ)*A.d^(0.25:ℝ) = A.d^2 := by
    rw [← Real.rpow_add dp,show (1.75:ℝ)+0.25 = 2 by norm_num,Real.rpow_two]
  rw [mul_assoc (A.θ*A.K^2), mul_assoc (2*A.B*A.r*A.Q^2), e]
  have cost := (mul_le_mul_of_nonneg_left A.upper
    (show 0 ≤ 2*A.θ by positivity)).trans o
  linarith only [mul_le_mul_of_nonneg_right cost
    (show 0 ≤ A.K^2*(A.B*A.d*A.Q) by positivity)]

end
end ABSS.Round
