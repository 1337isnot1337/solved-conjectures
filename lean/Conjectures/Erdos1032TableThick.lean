import Conjectures.Erdos1032Vertex

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

theorem thick (w : Width H m) (t : Slots (Digit k) H) (x : Vertex k R w) :
    ∃ U : Finset (Vertex k R w), m ≤ 2*U.card ∧
      ∀ y ∈ U, Vertex.Mark w t x y ∨ Vertex.Mark w t y x := by
  suffices ∃ n : ℕ, ∃ f : Fin n → Vertex k R w, Injective f ∧ m ≤ 2*n ∧
      ∀ i, Vertex.Mark w t x (f i) ∨ Vertex.Mark w t (f i) x by
    obtain ⟨n,f,inj,sz,h⟩ := this
    refine ⟨univ.map ⟨f,inj⟩,by simpa using sz,?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact h i
  rcases x with a|((⟨i,b,r,c,x⟩|⟨i,b,r,c,x⟩)|(⟨a,x⟩|⟨a,x⟩))
  · obtain ⟨p,b,e⟩ := t.all a
    refine ⟨m,Vertex.fixed (a.1,p,b),?_,by omega,fun i => Or.inl ?_⟩
    · intro i j h
      simpa [Vertex.fixed] using h
    have u := Vertex.Mark.extra (R:=R) (w:=w) (t:=t) a.1 p b i
    rw [e] at u
    exact u
  · refine ⟨m,Vertex.right i b r c,?_,by omega,
      fun y => Or.inl (Vertex.Mark.box i b r c x y)⟩
    intro i j h
    simpa [Vertex.right] using h
  · refine ⟨m,Vertex.left i b r c,?_,by omega,
      fun y => Or.inr (Vertex.Mark.box i b r c y x)⟩
    intro i j h
    simpa [Vertex.left] using h
  · refine ⟨m,Vertex.fixed a,?_,by omega,fun y => Or.inl (Vertex.Mark.pad a x y)⟩
    intro i j h
    simpa [Vertex.fixed] using h
  · refine ⟨w.size a,Vertex.small a,?_,w.half a,
      fun y => Or.inr (Vertex.Mark.pad a y x)⟩
    intro i j h
    simpa [Vertex.small] using h

end
end Erdos1032
