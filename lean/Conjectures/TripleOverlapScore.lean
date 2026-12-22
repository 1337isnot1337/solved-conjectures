import Conjectures.TripleOverlapPairs

/-! Bound the sum of joint strike probabilities on edges incident to one cell. -/

namespace ABSS.Round
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  (A : Round S) {a : Cell V}

theorem row_both (d1 : 1 ≤ A.d) (va : S.allowed a) :
    ∑ c ∈ S.clash a, A.both a c ≤ A.r*A.Q^2*A.d^(1.75:ℝ) := by
  have dp := zero_lt_one.trans_le d1
  have rn := A.r0
  by_cases sp : SparseRows G.R
  · have total : ∑ y ∈ univ.filter (G.R a.1), overlap G a.1 y ≤ A.d^(1.75:ℝ) :=
      sp A.d d1 A.sh.degree a.1
    have nn (y : V) : 0 ≤ A.Q * (overlap G a.1 y * A.r) :=
      mul_nonneg A.sh.q0 (mul_nonneg (Nat.cast_nonneg _) rn)
    refine (A.sum_by_row va (S.clash a) (univ.filter (G.R a.1)) Subset.rfl
      (fun c h => mem_filter.mpr ⟨mem_univ _,(S.mem_clash.mp h).2.1⟩)
      (A.both a) (fun y => A.Q * (overlap G a.1 y * A.r))
      nn (fun c _ => A.joint_bound va c)).trans ?_
    rw [← mul_sum,← sum_mul]
    linarith only [mul_le_mul_of_nonneg_left total (mul_nonneg rn (sq_nonneg A.Q))]
  · have zero (c : Cell V) (h : c ∈ S.clash a) : A.both a c = 0 := by
      rw [both,A.M.risk_sum]
      apply sum_eq_zero
      intro z hz
      obtain ⟨_,e,k⟩ := mem_filter.mp hz
      exact (G.triangle sp (S.mem_clash.mp h).2 e k).elim
    rw [sum_eq_zero zero]
    positivity

end
end ABSS.Round
