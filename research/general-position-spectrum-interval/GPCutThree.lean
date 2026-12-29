import GPCutBound

/-!
# Score three at a cut vertex

One traceable side through z suffices. The other side can have any
structure. This formalizes the theorem of SINGLETON.md.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U D : Arcs V} {A B : Finset V} {z : V}

/-- Orient into z. Along with one vertex from each open side it induces
a transitive orientation, since every induced arc ends at z. -/
theorem Joint.capacity (j : Joint U A B z) (o : Orients U D) : 3 ≤ cap U univ := by
  classical
  obtain ⟨a,ha,na⟩ := j.left
  obtain ⟨b,hb,nb⟩ := j.right
  obtain ⟨E,mv,sink⟩ := Joint.make_sink j.sym o z
  have ab := (ne_of_mem_of_not_mem hb (j.out ha na)).symm
  have miss : ¬ U a b := fun e => j.flip.out hb nb (j.step ha na e)
  let T : Finset V := {a,b,z}
  have trans : TransitiveOn E T := by
    intro x hx y hy w _ xy yw
    exfalso
    simp only [T,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl
    · rcases hy with rfl | rfl | rfl
      · exact (mv.o _ _).2.1 xy xy
      · exact miss ((mv.o _ _).1 xy)
      exact sink _ yw
    · rcases hy with rfl | rfl | rfl
      · exact miss ((j.sym _ _).mpr ((mv.o _ _).1 xy))
      · exact (mv.o _ _).2.1 xy xy
      exact sink _ yw
    exact sink _ xy
  have size : T.card = 3 := by simp [T,ab,na,nb]
  rw [← size]
  exact Pair.trans_bound mv.o (subset_univ T) trans

/-- In a finite connected simple graph with a cut vertex, if either
side including the cut vertex has a Hamilton path then score two
implies score three. -/
theorem cut_vertex_three (j : Joint U A B z) (conn : ¬ DisconnectedOn U univ)
    (path : HasPath U A) (o : Orients U D) (small : score D ≤ 2) :
    ∃ E, Orients U E ∧ score E = 3 := by
  by_cases all : HasPath U univ
  · obtain ⟨a,_,ne⟩ := j.left
    have size := one_lt_card.mpr ⟨a,mem_univ _,z,mem_univ _,ne⟩
    rw [card_univ] at size
    exact (traceable_spectrum U j.sym j.loopless all size 3).mpr ⟨by decide,j.capacity o⟩
  have strong := (strong_or_path_connected j.sym o small conn).resolve_right all
  obtain ⟨r,L,R,ord,ends⟩ := j.choose_order path
  obtain ⟨E,f,same⟩ := j.orient o ord
  have hi := f.at_most_three o small strong same
  by_cases low : score E ≤ 2
  · obtain ⟨F,s,x,y,d,two⟩ := Joint.prepare f ends low
    have reach := (strong_or_path_connected j.sym d.o two conn).resolve_right all
    obtain ⟨H,h⟩ := d.change two reach
    refine ⟨H,h.mv.o,le_antisymm (h.upper two) ?_⟩
    by_contra! short
    have back := (strong_or_path_connected j.sym h.mv.o (by omega) conn).resolve_right all
    obtain ⟨n,w⟩ := back x z
    cases n with
    | zero => exact h.left_ne w
    | succ n =>
      obtain ⟨u,e,_⟩ := w
      exact h.sink _ e
  exact ⟨E,f.o,by omega⟩

end GPInterval.Rank
