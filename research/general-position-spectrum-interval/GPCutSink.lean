import GPCutAvoid
import GPModuleMoveBase

/-!
# Making the first vertex a sink

The change uses the endpoint move from GPModuleMoveBase. Shortest paths
on the right side are unchanged, as are forward segments on the left
that avoid the first vertex.
-/

namespace GPInterval.Rank.Joint
open Finset Two Pair.Top

variable {V : Type*} {U D E : Arcs V} {A B S : Finset V}
  {z a b c L R : V} {r : V → ℕ}

theorem make_sink (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D) (v : V) :
    ∃ E, ModuleMove U D E v ∧ ∀ x, ¬ E v x := by
  classical
  have g : General (Bip.rev D) {v} := by simp [General]
  obtain ⟨F,e,same,src,_⟩ := Track.make_source U _ sym (Bip.orients_rev sym o)
    v _ g (mem_singleton_self _)
  exact ⟨Bip.rev F,⟨Bip.orients_rev sym e,fun _ _ ha hb => same _ _ hb ha,.inl src⟩,src⟩

structure Sink (U D E : Arcs V) (A B : Finset V) (z : V) (r : V → ℕ) (L R : V) :
    Prop extends Ready U D A B z r L R where
  mv : ModuleMove U D E L
  sink : ∀ x, ¬ E L x
  strong : ∀ x y, Reach D x y
  right : Rooted E B z

theorem Ready.change [Fintype V] (d : Ready U D A B z r L R)
    (small : score D ≤ 2) (strong : ∀ x y, Reach D x y) : ∃ E, Sink U D E A B z r L R := by
  obtain ⟨F,mv,sink⟩ := make_sink d.j.sym d.o L
  have ne {b} (hb : b ∈ B) : b ≠ L := ne_of_mem_of_not_mem hb (d.j.out d.hl d.left_ne)
  exact ⟨F,d,mv,sink,strong,d.j.retained d.o mv.o
    (fun _ hx _ hy => mv.same _ _ (ne hx) (ne hy)) (d.j.rooted d.o small strong)⟩

theorem Sink.up (d : Sink U D E A B z r L R) (ha : a ∈ A) (na : a ≠ L)
    (hb : b ∈ A) (le : r a ≤ r b) : Geo E a b (r b - r a) := by
  have nb : b ≠ L := by
    intro eq
    have := d.positive ha na
    rw [eq,d.first] at le
    omega
  exact d.mv.geo na nb (d.geo ha hb le) (d.avoid_up ha na hb le)

theorem Sink.to_cut (d : Sink U D E A B z r L R) (ha : a ∈ A) (na : a ≠ L) :
    Reach E a z := by
  obtain ⟨n,p⟩ := shortest (d.strong a z)
  exact ⟨n,(d.mv.geo na d.left_ne.symm p (d.avoid_z ha na)).1⟩

theorem Sink.from_cut (d : Sink U D E A B z r L R) (ha : a ∈ A) (le : a = L ∨ r z ≤ r a) :
    Reach E z a := by
  rcases le with rfl | le
  · obtain ⟨n,p⟩ := shortest (d.strong z a)
    exact ⟨n,d.mv.sink_walk d.o d.sink p⟩
  exact ⟨_,(d.up d.j.za d.left_ne.symm ha le).1⟩

/-- Any two selected vertices in the surviving forward order,
together with a selected point on B, force the later one past z. -/
theorem Sink.past (d : Sink U D E A B z r L R) (g : General E S)
    (ha : a ∈ A) (na : a ≠ z) (al : a ≠ L) (sa : a ∈ S)
    (hc : c ∈ A) (nc : c ≠ z) (cl : c ≠ L) (sc : c ∈ S) (lt : r a < r c)
    (hb : b ∈ B) (sb : b ∈ S) : r z < r c := by
  by_contra! le
  have acz := joined (d.up ha al hc lt.le) (d.up hc cl d.j.za le)
    (d.up ha al d.j.za (lt.le.trans le)) (by omega)
  have ab := (ne_of_mem_of_not_mem hb (d.j.out ha na)).symm
  have cb := (ne_of_mem_of_not_mem hb (d.j.out hc nc)).symm
  exact g a sa c sc b sb (ne_of_apply_ne r lt.ne) cb ab
    (d.j.flip.extend d.mv.o hb ha acz (d.right.reach _ hb).1)

/-- The sink argument of GPModuleThree, specialized to this order.
If an old shortest route continues past L, its distance to L cannot
drop. A new shorter final edge would reverse the unique exit from L
and thereby shorten the old continuation as well. -/
theorem Sink.protect (d : Sink U D E A B z r L R) (bl : b ≠ L) (cl : c ≠ L) (al : a ≠ L)
    (via : Between D b c L) (through : Between D b L a) : Between E b c L := by
  obtain ⟨i,j,bc,p,path⟩ := geo_between via
  have avoid : ¬ Between D b L c := by
    intro bad
    obtain ⟨_,_,q,_,t⟩ := geo_between bad
    have := geo_unique path q
    have := geo_unique bc t
    have := geo_pos p cl
    omega
  refine ⟨i,j,(d.mv.geo bl cl bc avoid).1,d.mv.sink_walk d.o d.sink p,?_⟩
  intro k lt w
  cases k with
  | zero => exact bl w
  | succ k =>
    obtain ⟨u,pre,e⟩ := last_arc w
    have ne : u ≠ L := by rintro rfl; exact d.sink _ e
    have old := d.mv.back bl ne pre
    rcases (d.o u L).2.2 ((d.mv.o u L).1 e) with edge | edge
    · exact path.2 _ lt (Two.append old (show Walk D 1 u L from ⟨L,edge,rfl⟩))
    obtain ⟨m,n,head,tail,full⟩ := geo_between through
    have := geo_unique head path
    cases n with
    | zero => exact al (show L = a from tail.1).symm
    | succ n =>
      obtain ⟨t,et,rest⟩ := geo_front tail
      obtain rfl := d.unique edge et
      exact full.2 (k+n) (by omega) (Two.append old rest.1)

end GPInterval.Rank.Joint
