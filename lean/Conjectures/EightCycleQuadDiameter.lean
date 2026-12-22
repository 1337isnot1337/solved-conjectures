import Conjectures.EightCycleQuadGraph
import Conjectures.EightCycleQuadCycle

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} {T R S : A → B → Prop} {H : SimpleGraph (A ⊕ B)}
  {a x y z : A} {b c d : B} {h k n : ℕ}

theorem opposite_three (h : H ≤ graph T) (o : Ordinary H)
    (f : extract H a b) (g : extract H z c) (ne : ¬ extract H a c) :
    ∃ d x, extract H a d ∧ extract H x d ∧ extract H x c := by
  have h₁ : live H (.inl a) := ⟨.inr b,f⟩
  have h₂ : live H (.inr c) := ⟨.inl z,SimpleGraph.Adj.symm g⟩
  rcases o.diameter h₁ h₂ with short|⟨u,v,w,p,q,r,s⟩
  · rcases short with eq|e|⟨u,p,q⟩|⟨u,v,p,q,r⟩
    · contradiction
    · exact (ne e).elim
    · cases u with
      | inl x => exact (no_left h p).elim
      | inr d => exact (no_right h q).elim
    cases u with
    | inl x => exact (no_left h p).elim
    | inr d =>
      cases v with
      | inr y => exact (no_right h q).elim
      | inl x => exact ⟨d,x,p,q.symm,r⟩
  cases u with
  | inl x => exact (no_left h p).elim
  | inr d =>
    cases v with
    | inr y => exact (no_right h q).elim
    | inl x =>
      cases w with
      | inl y => exact (no_left h r).elim
      | inr y => exact (no_right h s).elim

theorem closed_of_ordinary [Fintype A] [Fintype B] (h : H ≤ graph T) (o : Ordinary H)
    (large : 1 < H.edgeFinset.card) : Closed (extract H) where
  row := by
    intro x b p
    obtain ⟨u,ne,e⟩ := alternate o large (show H.Adj (.inl x) (.inr b) from p)
    cases u with
    | inl y => exact (no_left h e).elim
    | inr c => exact ⟨c,fun eq => ne (congrArg Sum.inr eq),e⟩
  col := by
    intro x b p
    obtain ⟨u,ne,e⟩ := alternate o large (show H.Adj (.inr b) (.inl x) from SimpleGraph.Adj.symm p)
    cases u with
    | inr c => exact (no_right h e).elim
    | inl y => exact ⟨y,fun eq => ne (congrArg Sum.inl eq),e.symm⟩
  step := fun f g n => opposite_three h o f g n

end
end EightCycle.Quad
