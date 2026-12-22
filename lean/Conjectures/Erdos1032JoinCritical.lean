import Conjectures.Erdos1032JoinColor

/-! Every proper spanning subgraph of the join is three-colorable. A missing internal edge lets one factor separate its bridge endpoint from the shared vertex. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

namespace Glue
variable (s : Glue D x u)

theorem missing_left (l : Critical G 3) (r : Critical H 3)
    (e : G.Adj x y) (w : H.Adj u v) (sub : K ≤ s.joined G H y v)
    (live : (cut G x y).Adj a b) (absent : ¬ K.Adj (s.L a) (s.L b)) :
    K.Colorable 3 := by
  obtain ⟨f,p,_⟩ := witness l live.1
  obtain ⟨g,q,eq⟩ := witness r w
  have ne : f x ≠ f y := by
    refine p ⟨e,?_⟩
    intro same
    apply live.2
    rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  apply s.mix sub f g _ (fun _ _ h _ => q h)
  · intro _
    rw [← eq,Equiv.swap_apply_left]
    exact ne.symm
  intro i j old edge
  refine p ⟨old.1,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact absent edge
  exact absent edge.symm

theorem critical (l : Critical G 3) (r : Critical H 3)
    (e : G.Adj x y) (w : H.Adj u v) :
    Critical (s.joined G H y v) 3 := by
  apply minimal (s.bridge e.ne) (s.blocked l r e)
  intro K sub
  by_contra no
  apply sub.not_ge
  intro p q h
  by_contra miss
  apply no
  rcases h with ⟨a,b,g,rfl,rfl⟩|⟨a,b,g,rfl,rfl⟩|⟨link,_⟩
  · exact s.missing_left l r e w sub.le g miss
  · exact s.flip.missing_left r l w e (by rw [s.reversed]; exact sub.le) g miss
  obtain ⟨f,ok,_⟩ := witness l e
  obtain ⟨g,pk,_⟩ := witness r w
  apply s.mix sub.le f g (fun _ _ h _ => ok h) (fun _ _ h _ => pk h)
  intro hit
  rcases link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (miss hit)
  exact False.elim (miss hit.symm)

end Glue

end
end Erdos1032.Join
