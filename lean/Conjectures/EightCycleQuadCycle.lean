import Conjectures.EightCycleQuadClosed

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} {T R S : A → B → Prop} {H : SimpleGraph (A ⊕ B)}
  {a x y z : A} {b c d : B} {h k n : ℕ}

open scoped Sym2
section
variable {V : Type} {G : SimpleGraph V} {u v w : V}

private theorem incoming (u w : V) (l : List V) :
    ∃ x ∈ u::l, (x,w) ∈ arc u l w := by
  induction l generalizing u with
  | nil => exact ⟨u,by simp,by simp [arc]⟩
  | cons v l ih =>
    obtain ⟨x,hx,h⟩ := ih v
    exact ⟨x,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ h⟩

theorem other_neighbor {l : List V} (e : Circuit G u l) (v : V) :
    ∃ x, x ≠ v ∧ G.Adj u x := by
  have h := e.long
  cases l with
  | nil => simp at h
  | cons a l =>
    have first : G.Adj u a := e.edges (u,a) (by simp [steps])
    by_cases ne : a = v
    swap
    · exact ⟨a,ne,first⟩
    subst v
    cases l with
    | nil => simp at h
    | cons b l =>
      obtain ⟨x,hx,hg⟩ := incoming b u l
      have edge : G.Adj x u :=
        e.edges (x,u) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
      have off : a ∉ b::l := (List.nodup_cons.mp (List.nodup_cons.mp e.simple).2).1
      exact ⟨x,fun eq => off (eq ▸ hx),edge.symm⟩

theorem alternate [Fintype V] (o : Ordinary G) (large : 1 < G.edgeFinset.card)
    (e : G.Adj u v) : ∃ x, x ≠ v ∧ G.Adj u x := by
  have pick : ∃ p ∈ G.edgeFinset, p ≠ s(u,v) := by
    by_contra! no
    exact large.not_ge (card_le_one.mpr fun p hp q hq => (no p hp).trans (no q hq).symm)
  obtain ⟨p,hp,ne⟩ := pick
  induction p using Sym2.inductionOn with
  | _ x y =>
    have edge : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hp
    have d : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := fun h => ne (Sym2.eq_iff.mpr h).symm
    obtain ⟨_,hc,_⟩ := (o e edge d).start
    exact other_neighbor hc v

end

end
end EightCycle.Quad
