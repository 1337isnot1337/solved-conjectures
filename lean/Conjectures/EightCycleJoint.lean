import Conjectures.EightCycleActive

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

variable {P} [Fintype C]

def Joint (P : Net C Z F M I O K D R) (z : Z) (H : SimpleGraph (Node Z M O))
    (i j : C) (d e s : Node Z M O) :=
  s.root = z ∧ ∃ d' e', P.level H z i d' ∧ P.level H z j e' ∧
    H.Adj s d' ∧ H.Adj s e' ∧ d'.tag = d.tag ∧ e'.tag = e.tag

theorem joint_of_four (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hc : P.B.Center Node.root H z) (hm : many (P.turns H z) R)
    (ha : P.endAt H z i h a) (ha' : P.endAt H z j h' a') (hne : i ≠ j)
    (hd : H.Adj a d) (he : H.Adj a' e) (hf : Four H a d' s e' a') :
    P.Joint z H i j d e s := by
  obtain ⟨_,hi,_,_⟩ := (projections hle).four hf (by simp [Base.Good,ha.2.1.symm,hne,ha'.2.1])
    (ha.2.walk_four ha'.2)
  have h₁ := ha.level_of hle hc hf.1
  have h₂ := ha'.level_of hle hc hf.2.2.2.symm
  refine ⟨?_,d',e',h₁,h₂,hf.2.1.symm,hf.2.2.1,
    same_tag hle ho hc hm ha hf.1 hd,same_tag hle ho hc hm ha' hf.2.2.2.symm he⟩
  rw [← hi,h₁.2,P.B.turn]

omit [Fintype C] in
theorem Joint.lines (hs : P.Joint z H i j d e s) (hle : H ≤ P.graph c) :
    s.tag-d.tag ∈ P.S.line i ∧ s.tag-e.tag ∈ P.S.line j := by
  obtain ⟨hr,x,y,hx,hy,h₁,h₂,h₃,h₄⟩ := hs
  rw [← h₃,← h₄]
  exact ⟨within hle h₁ (by rw [hr,hx.2]),within hle h₂ (by rw [hr,hy.2])⟩

theorem meet (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hc : P.B.Center Node.root H z) (hm : many (P.turns H z) R)
    (ha : P.endAt H z i h a) (ha' : P.endAt H z j h' a') (hne : i ≠ j)
    (hd : H.Adj a d) (he : H.Adj a' e) :
    ∃ s s', P.Joint z H i j d e s ∧ P.Joint z H i j d e s' ∧ s ≠ s' ∧
      (H.Adj s d ∨ H.Adj s' d) := by
  obtain ⟨u,s,v,u',s',v',h₁,h₂,hne',hd'⟩ := ho.far hd ha'.1 (ha.distant ha' hne hle)
  refine ⟨s,s',joint_of_four hle ho hc hm ha ha' hne hd he h₁,
    joint_of_four hle ho hc hm ha ha' hne hd he h₂,hne',?_⟩
  rcases hd' with rfl|rfl
  · exact Or.inl h₁.2.1.symm
  · exact Or.inr h₂.2.1.symm

end
end EightCycle.Net
