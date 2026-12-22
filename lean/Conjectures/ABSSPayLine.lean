import Conjectures.ABSSLoadArc

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

theorem energy_new {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.strength b x).total A ω ≤ (A.update ω).energy A.K b x := by
  rw [State.energy,State.line,A.part_eq,sum_filter]
  apply sum_le_sum
  intro i hi
  have v := (S.valid (b:=b) (x:=x) (i:=i)).mpr ⟨hx,hi⟩
  let a := cell b x i
  have z : 0 ≤ pot A.K ((A.update ω).w a) := by
    simp only [update]
    split
    · exact (A.pot_bounds_clip v).1
    · simp [pot]
  change (if ¬probed A.P (lineTest G b a) ω then pot A.K (A.clip a) else 0) ≤
    if A.avail ω (!b) i then pot A.K ((A.update ω).w a) else 0
  split
  next h =>
    have keep : A.avail ω (!b) i := by
      apply A.can_keep
      rintro ⟨z,j,k,e⟩
      refine h ⟨z,j,k,.inr ?_⟩
      simpa only [a,atIndex,side_other] using e
    have clear : ¬probed A.P (G.edge a) ω := by
      rintro ⟨z,j,k,e⟩
      exact h ⟨z,j,k,.inl e⟩
    simp [update,keep,clear]
  split <;> first | exact z | exact le_rfl

theorem energy_cost {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (1-A.θ)*S.energy A.K b x -
      2*A.θ/Real.log A.K * (∑ i ∈ S.line b x, S.w (cell b x i)*A.hz (cell b x i)) -
      (S.line b x).card * (2*A.delta^2*A.K) ≤ (A.strength b x).expected A := by
  have gain (i : V) (hi : i ∈ S.line b x) :=
    A.line_gain ((S.valid (b:=b) (x:=x) (i:=i)).mpr ⟨hx,hi⟩) b
  have h := sum_le_sum gain
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  exact h

end Round

end
end ABSS
