import Conjectures.KitaevReplacement

/-!
# A maximal odd tour leaves only separate components

Index the actual steps of a list tour by their ordered pairs of vertices.
If a remaining matched edge meets a longest good tour, the local exchange
tests force a new cost matrix which admits a longer tour.
-/

namespace KitaevTours.Obstruction
open Finset
open scoped Classical
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {D : Costs V} {T : Tour V} {a : ℕ}

private def arcs (u z : V) : List V → List (V × V)
  | [] => [(u,z)]
  | v :: vs => (u,v) :: arcs v z vs

private theorem arc_data (D : Costs V) (u z : V) (vs : List V) :
    (arcs u z vs).map Prod.fst = u :: vs ∧ (arcs u z vs).map Prod.snd = vs ++ [z] ∧
    ((arcs u z vs).map (fun e => D.c e.2 e.1)).sum = D.cost u z vs := by
  induction vs generalizing u with
  | nil => simp [arcs,Costs.cost]
  | cons v vs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih v
    simp [arcs,Costs.cost,h₁,h₂,h₃]

private theorem append_cost (D : Costs V) (u v z : V) (xs ys : List V) :
    D.cost u z (xs ++ v :: ys) = D.cost u v xs + D.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons w xs ih => simp [Costs.cost,ih,add_assoc]

private theorem rotate_path (D : Costs V) (u z : V) (xs ys : List V) {v w : V}
    (h : (v,w) ∈ arcs u z xs) :
    ∃ l : List V, (v :: w :: l).Perm ((u :: xs) ++ (z :: ys)) ∧
      D.cost v v (w :: l) = D.cost u z xs + D.cost z u ys := by
  induction xs generalizing u ys with
  | nil =>
    simp only [arcs,List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨ys,List.Perm.refl _,rfl⟩
  | cons t xs ih =>
    rcases List.mem_cons.mp h with first|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      exact ⟨xs ++ z :: ys,List.Perm.refl _,by rw [Costs.cost,append_cost,Costs.cost,add_assoc]⟩
    obtain ⟨l,hl,hc⟩ := ih t (ys ++ [u]) tail
    refine ⟨l,hl.trans ?_,?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
    simp only [append_cost,Costs.cost] at hc ⊢
    omega

private theorem rotate_arc (D : Costs V) (T : Tour V) {v w : V}
    (size : 2 ≤ T.nodes.length) (h : (v,w) ∈ arcs T.root T.root T.tail) :
    ∃ vs, (v :: w :: vs).Perm T.nodes ∧ D.cost v v (w :: vs) = T.price D := by
  obtain ⟨u,xs⟩ := T
  cases xs with
  | nil => simp [Tour.nodes] at size
  | cons t xs =>
    change (v,w) ∈ (u,t) :: arcs t u xs at h
    rcases List.mem_cons.mp h with first|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      exact ⟨xs,List.Perm.refl _,rfl⟩
    obtain ⟨vs,hp,hc⟩ := rotate_path D t u xs [] tail
    exact ⟨vs,hp.trans List.perm_append_comm,hc.trans (Nat.add_comm _ _)⟩

variable [DecidableEq V] {I : Type*} [Fintype I] {mate : V → V}

/-- The abstract indexed tour corresponds to actual rotations of a list. -/
structure Indexed (T : Tour V) (C : Frame D I a) : Prop where
  vertices : univ.image C.u = T.nodes.toFinset
  step : ∀ i, C.u i ≠ C.u (C.next i)
  cut : ∀ i, ∃ vs, (C.u i :: C.u (C.next i) :: vs).Perm T.nodes ∧
    D.cost (C.u i) (C.u i) (C.u (C.next i) :: vs) = a

theorem indexed_tour (hg : Tour.Good D T a) (cost : T.price D = a) :
    ∃ (J : Type u) (_ : Fintype J) (C : Frame D J a), Indexed T C := by
  let L := arcs T.root T.root T.tail
  let P := L.toFinset
  have size : 2 ≤ T.nodes.length := by rw [hg.size]; have := hg.positive; omega
  obtain ⟨h₁,h₂,h₃⟩ := arc_data D T.root T.root T.tail
  have hf : (L.map Prod.fst).Nodup := h₁.symm ▸ hg.unique
  have hs : (L.map Prod.snd).Nodup := by
    rw [show L.map Prod.snd = _ from h₂]
    exact List.perm_append_comm.nodup_iff.mpr hg.unique
  let u (i : P) := i.val.1
  have image : univ.image u = T.nodes.toFinset := by
    ext x
    rw [List.mem_toFinset,Tour.nodes,← h₁,List.mem_map,mem_image]
    exact ⟨fun ⟨i,_,hi⟩ => ⟨i.1,List.mem_toFinset.mp i.2,hi⟩,
      fun ⟨e,he,hx⟩ => ⟨⟨e,List.mem_toFinset.mpr he⟩,mem_univ _,hx⟩⟩
  have follows (i : P) : ∃ j : P, u j = i.val.2 := by
    have hi : i.val.2 ∈ L.map Prod.snd := List.mem_map.mpr
      ⟨i.1,List.mem_toFinset.mp i.2,rfl⟩
    rw [show L.map Prod.snd = _ from h₂] at hi
    have hx : i.val.2 ∈ T.nodes := List.perm_append_comm.mem_iff.mp hi
    have him := List.mem_toFinset.mpr hx
    rw [← image] at him
    obtain ⟨j,_,hj⟩ := mem_image.mp him
    exact ⟨j,hj⟩
  choose s hnext using follows
  have inj : Function.Injective s := by
    intro i j h
    exact Subtype.ext (((List.nodup_map_iff_inj_on (List.Nodup.of_map _ hf)).mp hs) _ (List.mem_toFinset.mp i.2) _
      (List.mem_toFinset.mp j.2) ((hnext i).symm.trans ((congrArg u h).trans (hnext j))))
  let next := Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj)
  have hn (i : P) : u (next i) = i.val.2 := hnext i
  have rot (i : P) : ∃ vs, (u i :: u (next i) :: vs).Perm T.nodes ∧
      D.cost (u i) (u i) (u (next i) :: vs) = a := by
    rw [hn,← cost]
    exact rotate_arc D T size (List.mem_toFinset.mp i.2)
  have ne (i : P) : u i ≠ u (next i) := by
    obtain ⟨vs,hp,_⟩ := rot i
    exact fun he => (List.nodup_cons.mp (hp.nodup_iff.mpr hg.unique)).1 (by simp [he])
  have nd := List.Nodup.of_map _ hf
  have ho : Fintype.card P = 2*a + 1 := by
    have hl := congrArg List.length h₁
    rw [List.length_map] at hl
    rw [Fintype.card_coe, show P = L.toFinset from rfl, List.toFinset_card_of_nodup nd]
    exact hl.trans hg.size
  have hc : ∑ i, D.c (u (next i)) (u i) = a := by
    simp_rw [hn]
    exact (sum_coe_sort P (fun e => D.c e.2 e.1)).trans
      ((List.sum_toFinset _ nd).trans (h₃.trans cost))
  exact ⟨↥P,inferInstance,⟨u,next,fun i he => ne i (congrArg u he.symm),ho,hc⟩,
    image,ne,rot⟩

variable [Fintype V] {R : Finset V} {xs ys : List V} {x y z t : V}

private structure Bundle (R : Finset V) (mate : V → V) (l : List V) : Prop where
  nodup : l.Nodup
  outside : ∀ x ∈ l, x ∈ R
  closed : ∀ x ∈ l, mate x ∈ l

namespace Bundle
omit [DecidableEq V] [Fintype V]

private theorem perm (h : Bundle R mate xs) (p : ys.Perm xs) : Bundle R mate ys :=
  ⟨p.nodup_iff.mpr h.nodup, fun v hv => h.outside v (p.mem_iff.mp hv),
    fun v hv => p.mem_iff.mpr (h.closed v (p.mem_iff.mp hv))⟩

private theorem edge (m : MatchingOn G R mate) (hx : x ∈ R) : Bundle R mate [x,mate x] := by
  obtain ⟨hy,hi,ha⟩ := m x hx
  refine ⟨by simp [ha.ne],?_,?_⟩
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact hx
    exact hy
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> simp [hi]

private theorem two (m : MatchingOn G R mate) (hx : x ∈ R) (hz : z ∈ R)
    (hne : x ≠ z) (hne' : mate x ≠ z) : Bundle R mate [x,mate x,z,mate z] := by
  have h₁ := edge m hx
  have h₂ := edge m hz
  have hi := (m x hx).2.1
  have hj := (m z hz).2.1
  have h₃ : x ≠ mate z := fun h => hne' ((congrArg mate h).trans hj)
  have h₄ : mate x ≠ mate z := fun h =>
    hne (hi.symm.trans ((congrArg mate h).trans hj))
  change Bundle R mate ([x,mate x] ++ [z,mate z])
  refine ⟨List.nodup_append'.mpr ⟨h₁.nodup,h₂.nodup,?_⟩,?_,?_⟩
  · intro v hv hv'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv hv'
    rcases hv with rfl|rfl <;> tauto
  · intro v hv
    exact (List.mem_append.mp hv).elim (h₁.outside v) (h₂.outside v)
  intro v hv
  exact List.mem_append.mpr ((List.mem_append.mp hv).imp (h₁.closed v) (h₂.closed v))

end Bundle

/-- A candidate may use any permitted matrix on the same graph. The
initial matching is retained on the vertices outside the candidate. -/
structure Candidate (G : SimpleGraph V) (mate : V → V) (D : Costs V)
    (T : Tour V) (a : ℕ) : Prop where
  graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w)
  good : Tour.Good D T a
  rest : MatchingOn G (univ \ T.nodes.toFinset) mate

structure Longest (G : SimpleGraph V) (mate : V → V) (D : Costs V)
    (T : Tour V) (a : ℕ) : Prop extends Candidate G mate D T a where
  bound : ∀ {E U b}, Candidate G mate E U b → b ≤ a

private theorem Candidate.bound (h : Candidate G mate D T a) : a ≤ Fintype.card V := by
  have hh := card_le_univ T.nodes.toFinset
  rw [List.toFinset_card_of_nodup h.good.unique,h.good.size] at hh
  omega

theorem Candidate.longest (h : Candidate G mate D T a) :
    ∃ E U b, Longest G mate E U b := by
  let A := (range (Fintype.card V + 1)).filter fun b => ∃ E U, Candidate G mate E U b
  have ha : a ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.bound), D,T,h⟩
  obtain ⟨b,hb,maximal⟩ := exists_max_image A id ⟨a,ha⟩
  obtain ⟨E,U,hu⟩ := (mem_filter.mp hb).2
  refine ⟨E,U,b,hu,?_⟩
  intro F W c hc
  exact maximal c (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc.bound), F,W,hc⟩)

namespace Longest

variable {p : ℕ} {U : Tour V}

private theorem combined (h : Longest G mate D T a) (extra : Bundle (univ \ T.nodes.toFinset) mate xs) :
    (T.nodes ++ xs).Nodup := by
  refine List.nodup_append'.mpr ⟨h.good.unique,extra.nodup,?_⟩
  intro v hv hv'
  exact (mem_sdiff.mp (extra.outside v hv')).2 (List.mem_toFinset.mpr hv)

private theorem forbid (h : Longest G mate D T a) {E : Costs V}
    (graph : ∀ v w, v ≠ w → (Link E v w ↔ G.Adj v w))
    (extra : Bundle (univ \ T.nodes.toFinset) mate xs)
    (perm : U.nodes.Perm (T.nodes ++ xs)) (len : xs.length = 2*p) (pos : 0 < p)
    (cheap : U.price E ≤ a+p) : False := by
  have huge : Tour.Good E U (a+p) := by
    refine ⟨perm.nodup_iff.mpr (h.combined extra), ?_, by omega, cheap⟩
    rw [perm.length_eq, List.length_append, h.good.size, len]
    omega
  have rest : MatchingOn G (univ \ U.nodes.toFinset) mate := by
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    rw [List.mem_toFinset,perm.mem_iff,List.mem_append] at hn
    have hv' : v ∈ univ \ T.nodes.toFinset := mem_sdiff.mpr
      ⟨mem_univ _,fun he => hn (.inl (List.mem_toFinset.mp he))⟩
    obtain ⟨hm,inv,edge⟩ := h.rest v hv'
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,inv,edge⟩
    rw [List.mem_toFinset,perm.mem_iff,List.mem_append]
    rintro (hv|hv)
    · exact (mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hv)
    exact hn (.inr (inv ▸ extra.closed _ hv))
  exact (Nat.not_lt_of_ge (h.bound ⟨graph,huge,rest⟩)) (Nat.lt_add_of_pos_right pos)

/-- Joining at cost at most one rules out a cheap tour on the removed pairs. -/
private theorem budget (h : Longest G mate D T a)
    (extra : Bundle (univ \ T.nodes.toFinset) mate U.nodes)
    (len : U.nodes.length = 2*p) (pos : 0 < p) :
    a + p ≤ T.price D + U.price D := by
  have hs := h.good.size
  have hp := h.good.positive
  obtain ⟨W,perm,hw⟩ := Tour.pair_rule D T U (by omega) (by omega) extra.nodup
  by_contra! bad
  exact h.forbid h.graph extra perm len pos (by omega)

private theorem edge_price (h : Longest G mate D T a) (hx : x ∈ univ \ T.nodes.toFinset) :
    D.cost x x [mate x] = 1 := by
  have he := (h.rest x hx).2.2
  have hl := (h.graph _ _ he.ne).mpr he
  exact hl

theorem full_cost (h : Longest G mate D T a) (hx : x ∈ univ \ T.nodes.toFinset) :
    T.price D = a := by
  have he := h.budget (U := ⟨x,[mate x]⟩) (p := 1)
    (Bundle.edge h.rest hx) rfl (by decide)
  change a + 1 ≤ T.price D + D.cost x x [mate x] at he
  rw [h.edge_price hx] at he
  exact h.good.cheap.antisymm (Nat.le_of_add_le_add_right he)

variable {C : Frame D I a}

/-- A nonpositive head exchange would extend the current list by the
entire block, with no change of matrix. -/
private theorem charge (h : Longest G mate D T a) (idx : Indexed T C)
    (bundle : Bundle (univ \ T.nodes.toFinset) mate (x :: y :: xs))
    (len : (x :: y :: xs).length = 2*p) (pos : 0 < p)
    (cost : D.cost x x (y :: xs) ≤ p) : C.Expensive x y := by
  intro i
  obtain ⟨vs,perm,price⟩ := idx.cut i
  by_contra! small
  let U : Tour V := ⟨C.u i,y :: (xs ++ x :: C.u (C.next i) :: vs)⟩
  have hp : U.nodes.Perm (T.nodes ++ (x :: y :: xs)) := by
    refine List.Perm.trans ?_ (perm.append_right _)
    apply List.perm_iff_count.mpr
    intro v
    simp only [U,Tour.nodes,List.count_append,List.count_cons]
    omega
  apply h.forbid h.graph bundle hp len pos
  simp only [U,Tour.price,Costs.cost,append_cost] at cost price ⊢
  omega

private theorem four (h : Longest G mate D T a) (idx : Indexed T C)
    (bundle : Bundle (univ \ T.nodes.toFinset) mate [x,y,z,t]) : C.Four x y z t := by
  have hl := h.budget (U := ⟨x,[y,z,t]⟩) (p := 2) bundle rfl (by decide)
  have hu := h.good.cheap
  simp only [Tour.price,Costs.cost] at hl hu
  have rot : [z,t,x,y].Perm [x,y,z,t] := by
    apply List.perm_iff_count.mpr
    intro v
    simp only [List.count_cons,List.count_nil]
    omega
  dsimp only [Frame.Four]
  refine ⟨by omega,?_⟩
  intro he
  constructor
  · apply h.charge idx bundle (p := 2) rfl (by decide)
    simp only [Costs.cost]
    omega
  · apply h.charge idx (bundle.perm rot) (p := 2) rfl (by decide)
    simp only [Costs.cost]
    omega

private theorem no_contact (h : Longest G mate D T a) (idx : Indexed T C)
    (hx : x ∈ univ \ T.nodes.toFinset) (i : I) (contact : G.Adj (C.u (C.next i)) x) :
    False := by
  have bad : ∀ v ∈ univ \ T.nodes.toFinset, C.Expensive v (mate v) :=
    fun v hv => h.charge idx (Bundle.edge h.rest hv) (p := 1) rfl (by decide) (h.edge_price hv).le
  have tests : ∀ v ∈ univ \ T.nodes.toFinset, ∀ w ∈ univ \ T.nodes.toFinset,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v := by
    intro v hv w hw hne hne' _
    have both := Bundle.two h.rest hv hw hne hne'
    constructor
    · apply h.four idx (both.perm _)
      apply List.perm_iff_count.mpr
      intro u
      simp only [List.count_cons,List.count_nil]
      omega
    · apply h.four idx (both.perm _)
      apply List.perm_iff_count.mpr
      intro u
      simp only [List.count_cons,List.count_nil]
      omega
  have repl := C.replacement h.graph mate (by rw [idx.vertices]; exact h.rest)
    (by rw [idx.vertices]; exact bad) (by rw [idx.vertices]; exact tests)
    (by rw [idx.vertices]; exact hx) contact (idx.step _)
  obtain ⟨E,_,graph,_,_,longer⟩ := repl
  obtain ⟨vs,perm,cost⟩ := idx.cut i
  have good : Tour.Good D ⟨C.u i,C.u (C.next i) :: vs⟩ a :=
    ⟨perm.nodup_iff.mpr h.good.unique, perm.length_eq.trans h.good.size,
      h.good.positive,cost.le⟩
  let U : Tour V := ⟨C.u i,mate x :: x :: C.u (C.next i) :: vs⟩
  have hp : U.nodes.Perm (T.nodes ++ [x,mate x]) := by
    refine List.Perm.trans ?_ (perm.append_right _)
    apply List.perm_iff_count.mpr
    intro v
    simp only [U,Tour.nodes,List.count_append,List.count_cons,List.count_nil]
    omega
  have pair := Bundle.edge h.rest hx
  have extended := longer vs good (hp.nodup_iff.mpr (h.combined pair))
  exact h.forbid graph pair hp (p := 1) rfl (by decide) extended.cheap

/-- A good tour of maximum length has no edge to the remaining vertices. -/
theorem closed (h : Longest G mate D T a) : SemiTransitive.Closed G T.nodes.toFinset := by
  intro v hv x e
  by_contra hx
  have hout : x ∈ univ \ T.nodes.toFinset := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  obtain ⟨J,_,C,idx⟩ := indexed_tour h.good (h.full_cost hout)
  rw [← idx.vertices] at hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨i,rfl⟩ := C.next.surjective j
  exact h.no_contact idx hout i e

end Longest

/-- The maximal tour may use a changed cost matrix. Pad its realization
directly using the permitted pair sums. -/
private theorem Longest.pad (h : Longest G mate D T a) {k : ℕ} (budget : a ≤ k) :
    ∃ w, OnSet G T.nodes.toFinset k w := by
  obtain ⟨u,vs⟩ := T
  have cheap : D.cost u u vs ≤ k := h.good.cheap.trans budget
  obtain ⟨l,hl,hv⟩ := D.realize u u vs 0
  obtain ⟨r,hr⟩ := D.walk (D.legal_point u (0 + D.cost u u vs)) (D.legal_point u k)
    (by intro x; unfold Costs.point; omega)
  have hw := D.join hl hr
  let S := (u :: vs).toFinset
  let keep := fun x => decide (x ∈ S)
  have ok : ∀ x ∈ S, keep x := fun _ hx => decide_eq_true hx
  have visit (x) (hx : x ∈ S) : D.Visits (D.point u 0) (l ++ r) x := by
    obtain ⟨p,q,t,he,hp⟩ := hv x (List.mem_toFinset.mp hx)
    exact ⟨p,q ++ r,t,by rw [he,List.append_assoc],hp⟩
  change ∃ w, OnSet G S k w
  refine ⟨(l ++ r).filter keep,fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_,?_⟩
  · intro x hx
    rw [List.count_filter (ok x hx)]
    simpa [Costs.after,Costs.point] using congrFun hw.1 x
  · intro x hx y hy hn
    rw [alternates_filter keep (ok x hx) (ok y hy), ← h.graph x y hn, Link, add_comm]
    refine ⟨fun hxy => ?_,D.edge_alternates hw x y⟩
    have := D.visits_force (visit x hx) (visit y hy) hxy
    have := D.pair x y hn
    omega

private theorem matched_word (D : SemiTransitive G) (h : MatchingOn G R mate)
    (hc : SemiTransitive.Closed G R) {k : ℕ} (hk : 2 ≤ k) (budget : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  by_cases he : R.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hy,inv,edge⟩ := h x hx
    have hs : D.Balanced {x,mate x} := by
      refine ⟨x,[mate x],1,by simp,by simp [edge.ne],rfl,?_⟩
      rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ edge.ne).mpr edge]
    have hr : MatchingOn G (R \ {x,mate x}) mate := by
      intro v hv
      obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
      obtain ⟨hm,hi,ha⟩ := h v hv'
      refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,ha⟩
      simp only [mem_insert,mem_singleton] at hn ⊢
      rintro (h₁|h₂)
      · exact hn (.inr (hi.symm.trans (congrArg mate h₁)))
      exact hn (.inl (hi.symm.trans ((congrArg mate h₂).trans inv)))
    have sub : {x,mate x} ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
    have eq := union_sdiff_of_subset sub
    have result := hs.finish hr (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
      (by rwa [eq]) hk (by rwa [eq])
    rwa [eq] at result
  rw [not_nonempty_iff_eq_empty.mp he]
  exact ⟨[], by constructor <;> simp⟩

/-- A permitted good odd tour and a matching on its complement suffice
for the half-order bound, even if the graph is disconnected. -/
theorem Candidate.word (h : Candidate G mate D T a) (orientation : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨E,U,b,maximal⟩ := h.longest
  let S := U.nodes.toFinset
  have hS : SemiTransitive.Closed G S := maximal.closed
  have hr : SemiTransitive.Closed G (univ \ S) := by
    intro x hx y hxy
    exact mem_sdiff.mpr ⟨mem_univ _,fun hy => (mem_sdiff.mp hx).2 (hS y hy x hxy.symm)⟩
  have hs : S.card = 2*b+1 :=
    (List.toFinset_card_of_nodup maximal.good.unique).trans maximal.good.size
  have hsub := card_le_univ S
  have hk : 2 ≤ Fintype.card V / 2 := by omega
  obtain ⟨l,hl⟩ := maximal.pad (show b ≤ Fintype.card V / 2 by omega)
  have budget : (univ \ S).card ≤ 2 * (Fintype.card V / 2) := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    omega
  obtain ⟨r,hrr⟩ := matched_word orientation maximal.rest hr hk budget
  have hd : Disjoint S (univ \ S) :=
    disjoint_left.mpr fun _ hx h' => (mem_sdiff.mp h').2 hx
  have hw : OnSet G univ (Fintype.card V / 2) (l ++ r) := by
    have eq := union_sdiff_of_subset (subset_univ S)
    exact eq ▸ hl.concat hrr hd hS hk
  have hc := fun x => hw.copies x (mem_univ x)
  refine ⟨l ++ r,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,hw.adj x (mem_univ x) y (mem_univ y) hne]

end
end KitaevTours.Obstruction

namespace KitaevTours
open Finset Obstruction
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : List V} {mate : V → V}

/-- Kitaev's half-order bound for a partition into matching edges and
odd graph cycles, at every order at least four. -/
theorem Represents.edges_and_odd_cycles (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (cycles : List (Tour V)) (odd : ∀ T ∈ cycles, T.OddCycle G)
    (unique : (cycles.flatMap Tour.nodes).Nodup)
    (matching : MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases he : Even (Fintype.card V)
  · exact hw.even_fractional hn he cycles odd unique matching
  have no : ¬ Even (cycles.flatMap Tour.nodes).length := by
    rintro ⟨n,hs⟩
    have hr := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ,List.toFinset_card_of_nodup unique] at hr
    have sub := card_le_univ (cycles.flatMap Tour.nodes).toFinset
    rw [List.toFinset_card_of_nodup unique] at sub
    obtain ⟨m,hm⟩ := hr
    exact he ⟨n+m,by omega⟩
  have ne : cycles ≠ [] := by
    rintro rfl
    exact no ⟨0,rfl⟩
  let D := hw.orientation
  rcases Tour.reduce_cycles D cycles ne odd unique with ⟨T,a,good,perm⟩|⟨T,U,a,b,ht,hu,perm⟩
  · have h : Candidate G mate D.costs T a := by
      refine ⟨?_,good,?_⟩
      · intro x y hne
        rw [Link,add_comm]
        exact D.pair_iff x y hne
      rwa [List.toFinset_eq_of_perm _ _ perm]
    exact h.word D hn
  have hl := perm.length_eq
  rw [List.length_append,ht.size,hu.size] at hl
  exact (no ⟨a+b+1,by omega⟩).elim

end KitaevTours
