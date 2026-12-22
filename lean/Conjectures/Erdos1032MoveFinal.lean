import Conjectures.Erdos1032MovePair

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

theorem addressed (a : Address k H R m) {u v : Vertex k R w} (h : Mark w t u v) :
    ∃ s, pinpoint a w t s = (u,v) := by
  have add (i : Copy) : i-1+1 = i := by decide +revert
  cases h with
  | box i b r c x y =>
    obtain ⟨j,hj⟩ := a.onto c
    obtain ⟨s,g,q,l,z⟩ := a.pick (i-1) (.inl (.inl b)) (r,x) (j,y)
    exact ⟨s,by simp only [pinpoint,g,q,l,z,hj,add]⟩
  | pad a' x y =>
    obtain ⟨i,p,r⟩ := a'
    obtain ⟨j,rfl⟩ := w.onto _ x
    obtain ⟨s,g,q,l,z⟩ := a.pick (i-1) (.inl (.inr p)) (r,j) (r,y)
    refine ⟨s,?_⟩
    have eq : s.1+1 = i := by rw [g,add]
    subst i
    rw [pinpoint,q,l,z]
  | extra i p r y =>
    obtain ⟨s,g,q,l,z⟩ := a.pick (i-1) (.inr p) (r,y) (r,y)
    exact ⟨s,by simp only [pinpoint,g,q,l,z,add]⟩

theorem Witness.move (ok : Witness a w t F) (_hm : 0 < m) :
    ∀ x y, Mark w t x y → ∃ s, ∀ u v, Mark w t u v → F s u = F s v → u = x ∧ v = y := by
  intro x y h
  obtain ⟨s,eq⟩ := addressed a h
  exact ⟨s,fun _ _ m e => Prod.mk.inj ((ok.sole s m e).trans eq)⟩
end
end Erdos1032
