import Conjectures.ABSSPayPair
import Conjectures.TripleCharge

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem score_mean {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.pairsTest b x).expected A ≤
      (1-3*A.θ)*S.score b x + 70*A.delta^2*A.K^2*(A.B*A.d*A.Q) +
        A.θ*A.K^2 * (∑ u ∈ S.arcs b x, A.both (cell b x u.1) u.2) := by
  have h (u : State.Arc V) (hu : u ∈ S.arcs b x) :=
    A.edge_mix ((S.valid (b:=b) (x:=x) (i:=u.1)).mpr ⟨hx,(S.arc.mp hu).1⟩)
      (S.arc.mp hu).2.1 (S.arc.mp hu).2.2 b
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum]
  refine add_le_add ?_ le_rfl
  refine add_le_add le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right (State.size_arcs A.sh hx)
    (mul_nonneg (sq_nonneg A.delta) (sq_nonneg A.K))]

theorem drift_pair {γ : ℝ} {ω : V → Option V} (h : A.Good γ ω)
    (small : A.delta^2 ≤ γ) (pb : 0 < A.B)
    (d1 : 1 ≤ A.d) (o : 2*A.θ*A.H ≤ γ*A.d^(0.25:ℝ))
    {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.update ω).score b x ≤
      (1-3*A.θ)*S.score b x + A.err γ*(A.B*A.d*A.Q) := by
  have pos : 0 ≤ γ := (sq_nonneg _).trans small
  have hm : 0 ≤ A.B*A.d*A.Q := by
    linarith only [(Nat.cast_nonneg _).trans (State.size_arcs A.sh hx)]
  have diff := (abs_le.mp (h.pairs b x hx)).2
  change _ ≤ γ*(A.B*A.d*A.Q) at diff
  have s := A.spill_size ω h pos hx
  have u := mul_le_mul_of_nonneg_right s (sq_nonneg A.K)
  have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small (sq_nonneg A.K)) hm
  have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A.ksq pos) hm
  apply (A.score_new ω hx).trans
  unfold err
  linarith only [u,r,p,diff,A.score_mean hx,A.overlap_le pb d1 o hx,
    mul_nonneg (mul_nonneg pos (sq_nonneg A.K)) hm]

end Round

end
end ABSS
