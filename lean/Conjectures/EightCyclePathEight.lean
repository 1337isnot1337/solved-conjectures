import Conjectures.EightCyclePathArc

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

theorem Layer.eight (h : Layer G A B S L R) (ha : Tip G A S L a) (hw : Tip G A S R w)
    (aw : a ≠ w) (real : Realizes H S (full L R a w))
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (left : L x ≠ L y) (right : R x ≠ R y) :
    Enclosed H (full L R a w x) (full L R a w y) := by
  obtain ⟨p,q⟩ := real.full_tail.tail_spoke.arms hx
  obtain ⟨s,t⟩ := real.full_tail.tail_spoke.arms hy
  have u := real.full_tail.tip hx
  have v := real.full_tail.tip hy
  have j := real.full_rev_tail.tip hx
  have k := real.full_rev_tail.tip hy
  refine ⟨a,[L x,x,R x,w,R y,y,L y],⟨?_,by simp,?_⟩,by simp,?_⟩
  · simp [j.ne,p.ne',q.ne,u.ne',v.ne,t.ne',s.ne,k.ne,
      left,right,ne,aw,h.apart x hx x hx,h.apart x hx y hy,
      (h.apart y hy x hx).symm,(h.apart y hy y hy).symm,
      ha.ne hx,ha.ne hy,(hw.ne hx).symm,hw.ne hy,
      h.diff ha.side (h.right _ hx),h.diff ha.side (h.right _ hy),
      (h.diff hw.side (h.left _ hx)).symm,h.diff hw.side (h.left _ hy),
      (h.diff (h.center hy) (h.left _ hx)).symm,(h.diff (h.center hy) (h.right _ hx)).symm,
      h.diff (h.center hx) (h.right _ hy),h.diff (h.center hx) (h.left _ hy)]
  · simp [steps,j,p.symm,q,u.symm,v,t.symm,s,k.symm]
  rintro i z (h₁|h₂)
  · rcases h₁ with ⟨rfl,rfl⟩|((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩) <;> simp [Uses,steps]
  rcases h₂ with ⟨rfl,rfl⟩|((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩) <;> simp [Uses,steps]

end Path
end
end EightCycle
