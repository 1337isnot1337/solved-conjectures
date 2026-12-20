import Conjectures.ABSSRisk

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem index_joint (b e : Bool) (x y : V) (diff : b = e → x ≠ y) :
    risk A.P (fun c => atIndex b x c ∧ atIndex e y c) ≤ A.θ := by
  have lt : A.r ≤ A.θ :=
    (le_mul_of_one_le_left A.r0 (by linarith [A.sh.d0,A.sh.q0] : 1 ≤ 1+A.d+A.Q)).trans A.narrow
  apply le_trans _ lt
  rw [← one_mul A.r]
  refine A.M.risk_card A.max_p A.r0 ?_
  rw [Nat.cast_le_one]
  refine card_le_one.mpr ?_
  rintro ⟨a,i⟩ h ⟨c,j⟩ k
  obtain ⟨_,h₁,h₂⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h
  obtain ⟨_,k₁,k₂⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp k
  cases b <;> cases e <;> simp [atIndex,side] at * <;> grind

theorem joined {E F : Cell V → Prop} {x y l : ℝ}
    (a : risk A.P E = x) (b : risk A.P F = y)
    (h : risk A.P (fun z => E z ∧ F z) ≤ l) :
    x + y - l ≤ risk A.P (fun z => E z ∨ F z) ∧
      risk A.P (fun z => E z ∨ F z) ≤ x + y := by
  rw [← a,← b]
  exact ⟨by linarith [risk_pair A.P E F],A.M.risk_union E F⟩

theorem disjoint_risk {a c : Cell V} (e : G.edge a c) :
    risk A.P (fun z => G.edge a z ∨ G.edge c z) = A.hz a + A.hz c := by
  have p := risk_pair A.P (G.edge a) (G.edge c)
  have h : risk A.P (fun z => G.edge a z ∧ G.edge c z) = 0 :=
    risk_empty _ (fun _ t => G.triangle e t.1 t.2)
  rw [h,add_zero] at p
  exact p

end Round

end
end ABSS
