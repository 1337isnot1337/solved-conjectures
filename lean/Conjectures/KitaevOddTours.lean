import Conjectures.KitaevTriple
import Conjectures.KitaevComponents

/-!
# Combining a family of odd cycles and inserting the matching

Orient the cycles cheaply and reduce any nonempty family to one or two
good tours. For even order, pair the last two tours and insert the matched
edges. Closed sets with no further insertion can be handled separately.
-/

namespace KitaevTours
open Finset SemiTransitive
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

namespace Tour

/-- A simple graph cycle of length 2a+1, with a positive. -/
def OddCycle (G : SimpleGraph V) (T : Tour V) : Prop :=
  (∃ a : ℕ, 0 < a ∧ T.nodes.length = 2*a+1) ∧ T.nodes.Nodup ∧
    List.IsChain G.Adj (T.nodes ++ [T.root])

private theorem all_edges {u z : V} {xs : List V}
    (h : List.IsChain G.Adj (u :: (xs ++ [z]))) :
    edgeSteps G u z xs = xs.length + 1 := by
  induction xs generalizing u with
  | nil =>
    have ha : G.Adj u z := (List.isChain_cons_cons.mp h).1
    simp [edgeSteps, ha]
  | cons v xs ih =>
    obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp h
    rw [edgeSteps,ite_eq_left ha,ih hb,List.length_cons,add_comm 1]

theorem OddCycle.orient (D : SemiTransitive G) {T : Tour V} (h : OddCycle G T) :
    ∃ S : Tour V, ∃ a, Good D.costs S a ∧ S.nodes.Perm T.nodes := by
  obtain ⟨⟨a,ha,hsize⟩,hn,hadj⟩ := h
  have he := D.reverse_bound T.root T.root T.tail
  rw [all_edges hadj] at he
  simp only [nodes,List.length_cons] at hsize
  by_cases hle : T.price D.costs ≤ a
  · exact ⟨T,a,⟨hn,hsize,ha,hle⟩,List.Perm.refl _⟩
  let S : Tour V := ⟨T.root,T.tail.reverse⟩
  have perm : S.nodes.Perm T.nodes := (List.reverse_perm T.tail).cons _
  refine ⟨S,a,⟨perm.nodup_iff.mpr hn, perm.length_eq.trans hsize,ha,?_⟩,perm⟩
  unfold price at hle
  change D.costs.cost T.root T.root T.tail.reverse ≤ a
  omega

/-- The two possible stopping states after repeated triple joins. -/
def Reduced (D : Costs V) (xs : List V) : Prop :=
  (∃ S : Tour V, ∃ a, Good D S a ∧ S.nodes.Perm xs) ∨
  (∃ S T : Tour V, ∃ a b, Good D S a ∧ Good D T b ∧ (S.nodes ++ T.nodes).Perm xs)

/-- A list of pairwise disjoint odd graph cycles reduces to one or two
good tours whose vertices are exactly the original list, up to order. -/
theorem reduce_cycles (D : SemiTransitive G) (ts : List (Tour V)) (hne : ts ≠ [])
    (cycles : ∀ T ∈ ts, OddCycle G T) (unique : (ts.flatMap nodes).Nodup) :
    Reduced D.costs (ts.flatMap nodes) := by
  induction ts with
  | nil => exact (hne rfl).elim
  | cons T ts ih =>
    obtain ⟨S,a,hs,hp⟩ := (cycles T (by simp)).orient D
    rw [List.flatMap_cons] at unique ⊢
    by_cases h : ts = []
    · subst ts
      exact .inl ⟨S,a,hs,by simpa using hp⟩
    rcases ih h (fun U hu => cycles U (List.mem_cons_of_mem _ hu))
        (List.nodup_append'.mp unique).2.1 with ⟨U,b,hu,hq⟩|⟨U,W,b,c,hu,hw,hq⟩
    · exact .inr ⟨S,U,a,b,hs,hu,hp.append hq⟩
    have p : (S.nodes ++ U.nodes ++ W.nodes).Perm (T.nodes ++ ts.flatMap nodes) := by
      rw [List.append_assoc]
      exact hp.append hq
    obtain ⟨Z,hz,hg⟩ := triple_good hs hu hw (p.nodup_iff.mpr unique)
    exact .inl ⟨Z,_,hg,hz.trans p⟩

end Tour

variable [DecidableEq V] {S R : Finset V} {mate : V → V}

/-- A matching is needed only on the vertices outside the cycles. -/
def MatchingOn (G : SimpleGraph V) (R : Finset V) (mate : V → V) : Prop :=
  ∀ x ∈ R, mate x ∈ R ∧ mate (mate x) = x ∧ G.Adj x (mate x)

private theorem MatchingOn.split (h : MatchingOn G R mate) {x : V} (hx : x ∈ R) :
    {x,mate x} ⊆ R ∧ ({x,mate x} : Finset V).card = 2 ∧
    MatchingOn G (R \ {x,mate x}) mate := by
  obtain ⟨hm,hi,ha⟩ := h x hx
  refine ⟨insert_subset hx (singleton_subset_iff.mpr hm), by simp [ha.ne], ?_⟩
  intro y hy
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
  obtain ⟨hm',hi',ha'⟩ := h y hr
  refine ⟨mem_sdiff.mpr ⟨hm',?_⟩,hi',ha'⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (hyx|hyx)
  · exact hn (.inr (hi'.symm.trans (congrArg mate hyx)))
  exact hn (.inl (hi'.symm.trans ((congrArg mate hyx).trans hi)))

theorem MatchingOn.even (h : MatchingOn G R mate) : Even R.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨sub,hc,rest⟩ := h.split hx
      obtain ⟨n,hn⟩ := ih _ (sdiff_ssubset sub ⟨x,mem_insert_self _ _⟩) rest
      have hl := card_le_card sub
      rw [card_sdiff_of_subset sub] at hn
      exact ⟨n+1,by omega⟩
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨0,rfl⟩

namespace SemiTransitive
variable (D : SemiTransitive G)

/-- A tour on exactly S, of even length, at cost at most half its size. -/
def Balanced (S : Finset V) : Prop :=
  ∃ (u : V) (vs : List V) (r : ℕ), (∀ x, x ∈ S ↔ x ∈ u :: vs) ∧
    S.card = 2*r ∧ vs.length + 1 = 2*r ∧ D.costs.cost u u vs ≤ r

private theorem edge_balance {a b : V} (ha : G.Adj a b) : D.Balanced {a,b} := by
  refine ⟨a,[b],1,by simp,by simp [ha.ne],rfl,?_⟩
  rw [Costs.cost, Costs.cost, add_comm, (D.pair_iff a b ha.ne).mpr ha]

variable {D}

private theorem Balanced.insert_pair {a b : V} (hs : D.Balanced S) (ha : G.Adj a b)
    (hd : Disjoint S {a,b}) (link : ∃ x ∈ S, G.Adj x a) : D.Balanced (S ∪ {a,b}) := by
  obtain ⟨u,vs,r,seen,hc,hlen,cost⟩ := hs
  obtain ⟨x,hx,hadj⟩ := link
  obtain ⟨ys,hy,hm,hb⟩ :=
    D.insert_edge ha u vs r hlen cost ⟨x,(seen x).mp hx,hadj⟩
  refine ⟨u,ys,r+1,?_,?_,hy,hb⟩
  · intro y
    simp only [mem_union,mem_insert,mem_singleton,seen,List.mem_cons,hm]
    tauto
  rw [card_union_of_disjoint hd,hc,show ({a,b} : Finset V).card = 2 by simp [ha.ne]]
  omega

private theorem balance_of_reduced {xs : List V} (h : Tour.Reduced D.costs xs)
    (hn : xs.Nodup) (he : Even xs.length) : D.Balanced xs.toFinset := by
  rcases h with ⟨S,a,hs,hperm⟩|⟨S,T,a,b,hs,ht,hperm⟩
  · have h := hperm.length_eq
    have := hs.size
    obtain ⟨n,hn⟩ := he
    omega
  have hS : 2 ≤ S.nodes.length := by rw [hs.size]; have := hs.positive; omega
  have hT : 2 ≤ T.nodes.length := by rw [ht.size]; have := ht.positive; omega
  obtain ⟨U,hu,hcost⟩ := Tour.pair_rule D.costs S T hS hT ht.unique
  have p := hu.trans hperm
  have len := hperm.length_eq
  rw [List.length_append, hs.size, ht.size] at len
  refine ⟨U.root,U.tail,a+b+1,?_,?_,?_,?_⟩
  · intro x
    rw [List.mem_toFinset]
    exact p.mem_iff.symm
  · rw [List.toFinset_card_of_nodup hn]
    omega
  · have hlen := p.length_eq
    rw [Tour.nodes,List.length_cons] at hlen
    omega
  change U.price D.costs ≤ a+b+1
  have := hs.cheap
  have := ht.cheap
  omega

variable [Fintype V] {k : ℕ}

private theorem Balanced.word (hs : D.Balanced S) (cost : S.card ≤ 2*k) :
    ∃ w, OnSet G S k w := by
  obtain ⟨u,vs,r,seen,hc,_,bound⟩ := hs
  exact D.pad u vs (fun x => (seen x).mp) (by omega)

/-- Insert pairs with a link to the tour until its vertices form a closed
set. Restart with any remaining matched edge and concatenate the words. -/
theorem Balanced.finish (hs : D.Balanced S) (matching : MatchingOn G R mate)
    (disjoint : Disjoint S R) (closed : Closed G (S ∪ R))
    (hk : 2 ≤ k) (budget : (S ∪ R).card ≤ 2*k) :
    ∃ w, OnSet G (S ∪ R) k w := by
  induction R using Finset.strongInductionOn generalizing S with
  | _ R ih =>
    by_cases ne : R.Nonempty
    · have choice : ∃ a ∈ R, ¬ Closed G S → ∃ x ∈ S, G.Adj x a := by
        by_cases hc : Closed G S
        · obtain ⟨a,ha⟩ := ne
          exact ⟨a,ha,fun h => (h hc).elim⟩
        unfold Closed at hc
        push Not at hc
        obtain ⟨x,hx,a,hxa,ha⟩ := hc
        exact ⟨a,(mem_union.mp (closed x (mem_union_left _ hx) a hxa)).resolve_left ha,
          fun _ => ⟨x,hx,hxa⟩⟩
      obtain ⟨a,ha,link⟩ := choice
      obtain ⟨sub,_,rest⟩ := matching.split ha
      have hb := (matching a ha).2.2
      have hlt := sdiff_ssubset sub ⟨a,mem_insert_self _ _⟩
      have hd : Disjoint {a,mate a} (R \ {a,mate a}) :=
        disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx
      by_cases hc : Closed G S
      · have hr : Closed G R := by
          intro x hx y hxy
          exact (mem_union.mp (closed x (mem_union_right _ hx) y hxy)).resolve_left
            (fun h => disjoint_left.mp disjoint (hc y h x hxy.symm) hx)
        have hsmall := (card_le_card (show R ⊆ S ∪ R from fun _ h => mem_union_right _ h)).trans budget
        have hsmall' := (card_le_card (show S ⊆ S ∪ R from fun _ h => mem_union_left _ h)).trans budget
        obtain ⟨v,hv⟩ := hs.word hsmall'
        have hw := ih _ hlt (D.edge_balance hb) rest hd
          (by rwa [union_sdiff_of_subset sub]) (by rwa [union_sdiff_of_subset sub])
        rw [union_sdiff_of_subset sub] at hw
        obtain ⟨w,hw⟩ := hw
        exact ⟨v ++ w,hv.concat hw disjoint hc hk⟩
      have hj := hs.insert_pair hb (disjoint.mono_right sub) (link hc)
      have he : S ∪ {a,mate a} ∪ (R \ {a,mate a}) = S ∪ R := by
        rw [union_assoc, union_sdiff_of_subset sub]
      have hd' : Disjoint (S ∪ {a,mate a}) (R \ {a,mate a}) :=
        disjoint_union_left.mpr ⟨disjoint.mono_right sdiff_subset,hd⟩
      have hw := ih _ hlt hj rest hd' (by rwa [he]) (by rwa [he])
      rwa [he] at hw
    rw [not_nonempty_iff_eq_empty.mp ne, union_empty] at budget ⊢
    exact hs.word budget

end SemiTransitive

/-- The even-order case for vertices partitioned into matching edges and
odd graph cycles. The graph may be disconnected. -/
theorem Represents.even_fractional [Fintype V] {w : List V} (hw : Represents G w)
    (hn : 4 ≤ Fintype.card V) (he : Even (Fintype.card V))
    (cycles : List (Tour V)) (odd : ∀ T ∈ cycles, T.OddCycle G)
    (unique : (cycles.flatMap Tour.nodes).Nodup)
    (matching : MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases empty : cycles = []
  · subst cycles
    simp only [List.flatMap_nil,List.toFinset_nil,sdiff_empty] at matching
    exact hw.matched hn mate (fun x => (matching x (mem_univ x)).2.1)
      (fun x => (matching x (mem_univ x)).2.2)
  let D := hw.orientation
  let S := (cycles.flatMap Tour.nodes).toFinset
  have even : Even (cycles.flatMap Tour.nodes).length := by
    have hh := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ,List.toFinset_card_of_nodup unique] at hh
    have le := card_le_univ S
    unfold S at le
    rw [List.toFinset_card_of_nodup unique] at le
    obtain ⟨m,hm⟩ := he
    obtain ⟨n,hsize⟩ := hh
    exact ⟨m-n,by omega⟩
  have hs : D.Balanced S :=
    balance_of_reduced (Tour.reduce_cycles D cycles empty odd unique) unique even
  have hd : Disjoint S (univ \ S) := disjoint_left.mpr fun _ h hx => (mem_sdiff.mp hx).2 h
  have eq := union_sdiff_of_subset (subset_univ S)
  have hall := hs.finish matching hd (by rw [eq]; simp [Closed])
    (show 2 ≤ Fintype.card V / 2 by omega)
    (by rw [eq,card_univ]; obtain ⟨a,ha⟩ := he; omega)
  rw [eq] at hall
  obtain ⟨out,ho⟩ := hall
  have hc := fun x => ho.copies x (mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ho.adj x (mem_univ x) y (mem_univ y) hne]

end
end KitaevTours
