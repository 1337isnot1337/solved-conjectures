import Conjectures.ABSSGramDefs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}

namespace Round
variable (A : Round S) {i j x : V} {γ : ℝ} {ω : V → Option V}

theorem gram_restore (ω : V → Option V) (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i))
    (hx : x ∈ S.line true i) :
    (if A.avail ω false x then (A.update ω).w (x,i)*(A.update ω).w (x,j) else 0) ≤
      (if ¬probed A.P (sameTest G (x,i) (x,j)) ω then A.clip (x,i)*A.clip (x,j) else 0) +
      (if A.avail ω false x ∧ probed A.P (atIndex false x) ω then A.K^2 else 0) := by
  obtain ⟨u,v⟩ := S.cols hi hj hx
  have nn := (A.clip_product u v).1
  have nz : 0 ≤ (if ¬probed A.P (sameTest G (x,i) (x,j)) ω then
      A.clip (x,i)*A.clip (x,j) else 0) := ite_nonneg nn le_rfl
  have pos := add_nonneg nz (ite_nonneg (p:=A.avail ω false x ∧
    probed A.P (atIndex false x) ω) (sq_nonneg A.K) le_rfl)
  by_cases kept : A.avail ω false x
  · rw [ite_eq_left kept]
    by_cases left : probed A.P (G.edge (x,i)) ω
    · rw [show (A.update ω).w (x,i) = 0 from ite_eq_right (not_not.mpr left),zero_mul]
      exact pos
    by_cases right : probed A.P (G.edge (x,j)) ω
    · rw [show (A.update ω).w (x,j) = 0 from ite_eq_right (not_not.mpr right),mul_zero]
      exact pos
    rw [show (A.update ω).w (x,i) = A.clip (x,i) from ite_eq_left left,
      show (A.update ω).w (x,j) = A.clip (x,j) from ite_eq_left right]
    by_cases hit : probed A.P (atIndex false x) ω
    · rw [ite_eq_left (And.intro kept hit)]
      exact le_add_of_nonneg_of_le nz (A.clip_product u v).2
    have h : ¬probed A.P (sameTest G (x,i) (x,j)) ω := by
      rintro ⟨z,y,k,(a|b)|c⟩
      · exact left ⟨z,y,k,a⟩
      · exact right ⟨z,y,k,b⟩
      exact hit ⟨z,y,k,c⟩
    rw [ite_eq_left h]
    exact le_add_of_nonneg_right (ite_nonneg (sq_nonneg _) le_rfl)
  rw [ite_eq_right kept]
  exact pos

theorem gram_new (ω : V → Option V) (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) :
    (A.update ω).correlation i j ≤ (A.gram i j).total A ω +
      ((A.back ω false (S.line true i)).card:ℝ)*A.K^2 := by
  rw [State.correlation,State.line,A.part_eq,sum_filter]
  have h := sum_le_sum fun x hx => A.gram_restore ω hi hj (x:=x) hx
  rw [sum_add_distrib] at h
  have e : (∑ x ∈ S.line true i, if A.avail ω false x ∧ probed A.P (atIndex false x) ω
      then A.K^2 else 0) = ((A.back ω false (S.line true i)).card:ℝ)*A.K^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [e] at h
  exact h

end Round
end
end ABSS
