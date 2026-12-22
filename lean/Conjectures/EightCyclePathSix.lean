import Conjectures.EightCyclePathArc

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

theorem Layer.six (h : Layer G A B S L R) (hw : Tip G A S R w)
    (real : Realizes H S (tail L R w))
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (left : L x = L y) (right : R x ≠ R y) :
    Enclosed H (tail L R w x) (tail L R w y) := by
  obtain ⟨p,q⟩ := real.tail_spoke.arms hx
  obtain ⟨s,t⟩ := real.tail_spoke.arms hy
  rw [← left] at s
  have u := real.tip hx
  have v := real.tip hy
  refine ⟨L x,[x,R x,w,R y,y],⟨?_,by simp,?_⟩,by simp,?_⟩
  · simp [p.ne',s.ne',q.ne,t.ne',u.ne',v.ne,h.apart x hx x hx,h.apart x hx y hy,
      right,ne,hw.ne hy,(hw.ne hx).symm,(h.diff hw.side (h.left _ hx)).symm,
      h.diff (h.center hx) (h.right _ hy),(h.diff (h.center hy) (h.right _ hx)).symm]
  · simp [steps,p.symm,q,u.symm,v,t.symm,s]
  rintro i j (h₁|h₂)
  · rcases h₁ with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;> simp [Uses,steps]
  rcases h₂ with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;> simp [Uses,steps,← left]

end Path
end
end EightCycle
