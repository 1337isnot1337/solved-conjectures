import Conjectures.ABSSGramDefs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}

namespace Round
variable (A : Round S) {i j x : V} {γ : ℝ} {ω : V → Option V}

theorem both_cell (a c : Cell V) :
    A.both a c = ∑ z ∈ S.clash a, if G.edge c z then uncurry A.P z else 0 := by
  rw [both,A.M.risk_eq,← sum_filter,State.clash]
  congr 1
  ext z
  simp [and_assoc]

theorem both_bound (hi : i ∈ S.I) (hx : x ∈ S.line true i) :
    ∑ j ∈ S.part true (G.g i), A.both (x,i) (x,j) ≤ A.Q*A.H := by
  have va : S.allowed (x,i) := ⟨(S.mem_line.mp hx).1,hi,(S.mem_line.mp hx).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.hz_le va) A.sh.q0)
  rw [hz,A.M.risk_eq,mul_sum]
  simp_rw [A.both_cell]
  rw [sum_comm]
  apply sum_le_sum
  intro z hz
  have vz := (S.mem_clash.mp hz).1
  have cap : (((S.part true (G.g i)).filter fun j => G.edge (x,j) z).card:ℝ) ≤ A.Q := by
    apply le_trans _ (S.cross_size A.sh vz false x)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j h
    obtain ⟨m,ed⟩ := mem_filter.mp h
    have r : j ∈ S.line false x := by
      rw [State.line,(S.mem_line.mp hx).2]
      exact m
    exact mem_filter.mpr ⟨r,G.symm ed⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right cap (A.M.pos _ _)

theorem common_bound (hi : i ∈ S.I) :
    ∑ j ∈ S.part true (G.g i), A.common i j ≤ 2*A.B*(A.Q*A.H) := by
  unfold common
  rw [sum_comm]
  apply (sum_le_sum fun _ hx => A.both_bound hi hx).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (S.line_size A.sh true i) (mul_nonneg A.sh.q0 A.ph.le)

end Round
end
end ABSS
