import Conjectures.TripleOverlapScore

/-! Sum the joint strike bound over a complete active line. -/

namespace ABSS.Round
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  (A : Round S) {a : Cell V}

theorem total_both (d1 : 1 ≤ A.d) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    ∑ a ∈ S.arcs b x, A.both (cell b x a.1) a.2 ≤ 2*A.B*A.r*A.Q^2*A.d^(1.75:ℝ) := by
  rw [State.arcs,sum_sigma]
  refine (sum_le_sum (fun i hi => A.row_both d1 (S.valid.mpr ⟨hx,hi⟩))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have dn := A.sh.d0
  have rn := A.r0
  exact (mul_le_mul_of_nonneg_right (S.line_size A.sh b x) (by positivity)).trans_eq
    (by ring)

end
end ABSS.Round
