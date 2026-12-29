import GPCutForward

/-!
# Choosing endpoints and a direction

Use an order ending at z whenever possible. Otherwise z is internal
and the endpoints are nonadjacent. If the new score is still at most
two, reversing the order and all arcs if necessary gives a shortest
path from z through the last vertex to the first.
-/

namespace GPInterval.Rank.Joint
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B S : Finset V}
  {z a b L R : V} {r : V → ℕ}

theorem off_right [DecidableEq V] (j : Joint U A B z) (h : a ∈ S \ B) :
    a ∈ A ∧ a ≠ z ∧ a ∈ S :=
  let p := mem_sdiff.mp h
  ⟨(j.span _).resolve_right p.2,(ne_of_mem_of_not_mem j.zb p.2).symm,p.1⟩

theorem Forward.at_most_three [Fintype V] (f : Forward U E A B z r) (o : Orients U D)
    (small : score D ≤ 2) (strong : ∀ x y, Reach D x y)
    (same : ∀ x ∈ B, ∀ y ∈ B, D x y ↔ E x y) : score E ≤ 3 := by
  classical
  have k := f.j.retained o f.o same (f.j.rooted o small strong)
  obtain ⟨S,g,size⟩ := score_max E
  have ca : (S \ B).card ≤ 2 :=
    line_bound (r := r) g sdiff_subset
      (fun _ hx _ hy => f.ord.inj _ (f.j.off_right hx).1 _ (f.j.off_right hy).1)
      (fun _ hx _ hy => f.geo (f.j.off_right hx).1 (f.j.off_right hy).1)
  have cb := k.two (S ∩ B) inter_subset_right (sub_general g inter_subset_left)
  have := card_inter_add_card_sdiff S B
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S \ B).card by omega)
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < (S ∩ B).card by omega)
  obtain ⟨ha,na,sa⟩ := f.j.off_right ha
  obtain ⟨sb,hb⟩ := mem_inter.mp hb
  obtain ⟨sc,hc⟩ := mem_inter.mp hc
  have az := f.reach o strong ha f.j.za
  have za := f.reach o strong f.j.za ha
  rcases k.pair _ hb _ hc ne with h | h | h | h
  · exact f.j.block_start f.o g ha na sa hb sb hc sc ne az h
  · exact f.j.block_start f.o g ha na sa hc sc hb sb ne.symm az h
  · exact f.j.block_end f.o g ha na sa hb sb hc sc ne za h
  exact f.j.block_end f.o g ha na sa hc sc hb sb ne.symm za h

structure Ends (U : Arcs V) (A : Finset V) (z : V) (r : V → ℕ) (L R : V) : Prop where
  hl : L ∈ A
  hr : R ∈ A
  first : r L = 0
  last : r R + 1 = A.card
  left_ne : L ≠ z
  gap : z ≠ R → ¬ U R L

/-- The rotation from `rotate_cycle`, here on a finite subset. -/
private theorem rotate (ord : PathOrder U A r) (hz : z ∈ A)
    (close : ∀ x ∈ A, ∀ y ∈ A, r x + 1 = A.card → r y = 0 → U x y) :
    ∃ s, PathOrder U A s ∧ s z = 0 := by
  let s (x : V) := if r x < r z then A.card - r z + r x else r x - r z
  have := ord.lt _ hz
  refine ⟨s,⟨?_,?_,?_,?_⟩,by simp [s]⟩
  · intro x hx
    have := ord.lt _ hx
    unfold s
    split <;> omega
  · intro i hi
    by_cases h : i < A.card - r z
    · obtain ⟨x,hx,rx⟩ := ord.onto (r z + i) (by omega)
      exact ⟨x,hx,by unfold s; split <;> omega⟩
    obtain ⟨x,hx,rx⟩ := ord.onto (i - (A.card - r z)) (by omega)
    exact ⟨x,hx,by unfold s; split <;> omega⟩
  · intro x hx y hy eq
    have := ord.lt _ hx
    have := ord.lt _ hy
    apply ord.inj _ hx _ hy
    unfold s at eq
    split_ifs at eq <;> omega
  intro x hx y hy step
  have := ord.lt _ hx
  have := ord.lt _ hy
  by_cases next : r x + 1 = r y
  · exact ord.next _ hx _ hy next
  unfold s at step
  apply close _ hx _ hy <;> split_ifs at step <;> omega

theorem choose_order (j : Joint U A B z) (path : HasPath U A) :
    ∃ r L R, PathOrder U A r ∧ Ends U A z r L R := by
  obtain ⟨a,ha,ne⟩ := j.left
  have size := one_lt_card.mpr ⟨a,ha,z,j.za,ne⟩
  by_cases last : ∃ s, PathOrder U A s ∧ s z + 1 = A.card
  · obtain ⟨s,ord,eq⟩ := last
    obtain ⟨l,hl,first⟩ := ord.onto 0 (by omega)
    have nl : l ≠ z := by intro h; subst l; omega
    exact ⟨s,l,z,ord,hl,j.za,first,eq,nl,fun h => (h rfl).elim⟩
  have no (s : V → ℕ) (ord : PathOrder U A s) (first : s z = 0) : False :=
    last ⟨_,Pair.turn_segment j.sym ord,by omega⟩
  obtain ⟨s,ord⟩ := path
  obtain ⟨l,hl,first⟩ := ord.onto 0 (by omega)
  obtain ⟨t,ht,endt⟩ := ord.onto (A.card - 1) (by omega)
  refine ⟨s,l,t,ord,hl,ht,first,by omega,fun eq => no _ ord (eq ▸ first),?_⟩
  intro _ edge
  obtain ⟨u,order,h⟩ := rotate ord j.za (by
    intro x hx y hy rx ry
    rw [ord.inj _ hx _ ht (by omega),ord.inj _ hy _ hl (by omega)]
    exact edge)
  exact no _ order h

structure Ready (U D : Arcs V) (A B : Finset V) (z : V) (r : V → ℕ) (L R : V) : Prop
    extends Forward U D A B z r, Ends U A z r L R where
  via : z = R ∨ Between D z R L

private theorem rev_walk {n : ℕ} (p : Walk D n a b) : Walk (Bip.rev D) n b a := by
  induction n generalizing b with
  | zero => exact Eq.symm p
  | succ n ih =>
    obtain ⟨x,w,e⟩ := last_arc p
    exact ⟨x,e,ih w⟩

private theorem reversed (bt : Between D R L z) : Between (Bip.rev D) z L R := by
  obtain ⟨m,n,p,q,g⟩ := bt
  exact ⟨n,m,rev_walk q,rev_walk p,fun k lt w => g k (by omega) (rev_walk w)⟩

theorem prepare [Fintype V] (f : Forward U D A B z r) (ends : Ends U A z r L R)
    (small : score D ≤ 2) :
    ∃ E s x y, Ready U E A B z s x y ∧ score E ≤ 2 := by
  by_cases eq : z = R
  · exact ⟨D,r,L,R,⟨f,ends,.inl eq⟩,small⟩
  have l := ends.first
  have h := ends.last
  have := f.ord.lt _ f.j.za
  have lr := f.geo ends.hl ends.hr (by omega)
  have lz := f.geo ends.hl f.j.za (by omega)
  have zr := f.geo f.j.za ends.hr (by omega)
  have nl := ends.left_ne
  have nz : r L < r z := by by_contra! e; exact nl (f.ord.inj _ ends.hl _ f.j.za (by omega))
  have nr : r z < r R := by by_contra! e; exact eq (f.ord.inj _ f.j.za _ ends.hr (by omega))
  have ne : L ≠ R := fun e => (nz.trans nr).ne (congrArg r e)
  rcases f.j.flip.rooted_pair f.o small ends.hl ends.hr ne with bt | bt | bt | bt
  · obtain ⟨_,_,_,p,q⟩ := geo_between bt
    have := geo_unique lr p
    have := geo_unique zr q
    omega
  · exact ⟨D,r,L,R,⟨f,ends,.inr bt⟩,small⟩
  · obtain ⟨_,_,p,_,q⟩ := geo_between bt
    have := geo_unique lr p
    have := geo_unique lz q
    omega
  refine ⟨_,_,R,L,⟨f.turn,⟨ends.hr,ends.hl,by omega,by omega,
    Ne.symm eq,fun _ e => ends.gap eq ((f.j.sym _ _).mp e)⟩,.inr (reversed bt)⟩,?_⟩
  obtain ⟨S,g,size⟩ := score_max (Bip.rev D)
  rw [← size]
  exact (score_bound D S (Bip.general_rev g)).trans small

end GPInterval.Rank.Joint
