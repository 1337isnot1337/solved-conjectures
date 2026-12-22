import Conjectures.EightCyclePathArc

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

theorem Layer.four (h : Layer G A B S L R) (real : Realizes H S (spoke L R))
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (left : L x = L y) (right : R x = R y) :
    Enclosed H (spoke L R x) (spoke L R y) := by
  obtain ⟨p,q⟩ := real.arms hx
  obtain ⟨s,t⟩ := real.arms hy
  rw [← left] at s
  rw [← right] at t
  refine ⟨x,[L x,y,R x],⟨?_,by simp,?_⟩,by simp,?_⟩
  · simp [p.ne,q.ne,s.ne',t.ne,ne,h.apart x hx x hx]
  · simp [steps,p,s.symm,t,q.symm]
  rintro u v ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;>
    simp [Uses,steps,← left,← right]

end Path
end
end EightCycle
