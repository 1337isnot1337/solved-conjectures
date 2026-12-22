import Conjectures.KitaevOpenCut

/-!
# The small-neighborhood cases of surplus one

With just one neighbor, postpone the final exit until every matching
edge has been inserted. With none, either set the isolate aside or
insert it into an odd tour using its rounding allowance.
-/

namespace KitaevTours
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {A R : Finset V} {x : V} {mate : V → V}

namespace OpenList

variable [Fintype V]

/-- On a list avoiding A and its neighborhood, no step carries a full
visit surcharge. The final step to the unique neighbor costs zero. -/
private theorem late_exit (H : Normalized G A D.costs F)
    (one : (neighbors G A).card = 1) {s : V} (hs : s ∈ neighbors G A)
    (xs : List V) (away : ∀ v ∈ xs, v ∉ A ∧ v ∉ neighbors G A) :
    price G (neighbors G A) F (xs ++ [s]) = price G A F xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨va,vn⟩ := away v List.mem_cons_self
    cases vs with
    | nil =>
      obtain ⟨w,hw,zero⟩ := H.exit v va
      have eq : w = s := by
        obtain ⟨u,hu⟩ := card_eq_one.mp one
        rw [hu,mem_singleton] at hw hs
        exact hw.trans hs.symm
      subst w
      simp [price,cost,step,vn,zero]
    | cons u us =>
      have tail := ih (fun a ha => away a (List.mem_cons_of_mem _ ha))
      change step G (neighbors G A) F v u + price G (neighbors G A) F ((u :: us) ++ [s]) =
        step G A F v u + price G A F (u :: us)
      rw [tail]
      simp [step,va,vn]

variable [DecidableEq V]

theorem single_neighbor (H : Normalized G A D.costs F)
    (one : (neighbors G A).card = 1) (two : A.card = 2)
    (ne : (univ \ (A ∪ neighbors G A)).Nonempty)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (inside : (cs.flatMap Tour.nodes).toFinset ⊆ univ \ (A ∪ neighbors G A))
    (matching : MatchingOn G ((univ \ (A ∪ neighbors G A)) \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  let S := neighbors G A
  let L := univ \ (A ∪ S)
  have disj : Disjoint A S := separated H
  have part (x) (hx : x ∈ L) : x ∉ A ∧ x ∉ S := by
    have h := (mem_sdiff.mp hx).2
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs => h (mem_union_right _ hs)⟩
  obtain ⟨U,un,size,sub,cheap,rest⟩ := initial_tour D ne cs odd unique inside matching
  have contained (x) (hx : x ∈ U.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  obtain ⟨xs,s,p,hs,bound⟩ := cut G S F U (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) (Tour.price_pos F U size un)
  have dist (x) (hx : x ∈ xs) := contained x (p.mem_iff.mp hx)
  change price G (neighbors G A) F (xs ++ [s]) + 1 ≤ U.price F at bound
  rw [late_exit H one hs xs dist,H.tours U (fun x hx => (contained x hx).1)] at bound
  have eq := List.toFinset_eq_of_perm _ _ p
  rw [← eq] at rest sub
  change xs.toFinset ⊆ L at sub
  change MatchingOn G (L \ xs.toFinset) mate at rest
  have nodup := p.nodup_iff.mpr un
  have len := p.length_eq
  have hr (x) (hx : x ∈ L \ xs.toFinset) : x ∉ A ∧ x ∉ xs := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    exact ⟨(part x hl).1,fun he => hn (List.mem_toFinset.mpr he)⟩
  -- A has size two and stays outside the list. Thus the insertion
  -- estimate applies with b = length - 2 and no surcharge anywhere.
  obtain ⟨ys,uy,cover,budget⟩ := fill_matching (S := A) (b := xs.length - 2)
    H.graph (by omega) rest hr nodup (by omega) (by omega)
  have all (x) : x ∈ ys ↔ x ∈ L := by
    rw [cover,mem_sdiff,List.mem_toFinset]
    have h : x ∈ xs → x ∈ L := fun hx => sub (List.mem_toFinset.mpr hx)
    tauto
  have away (x) (hx : x ∈ ys) := part x ((all x).mp hx)
  have exit := late_exit H one hs ys away
  have ns : s ∉ ys := fun h => (away s h).2 hs
  have more : (ys ++ [s]).Nodup := by
    refine List.nodup_append'.mpr ⟨uy,by simp,?_⟩
    intro x hx hx'
    exact ns ((List.mem_singleton.mp hx') ▸ hx)
  have cov (x) : x ∈ ys ++ [s] ↔ x ∉ A := by
    have eqS : S = {s} := by
      obtain ⟨u,hu⟩ := card_eq_one.mp one
      change neighbors G A = {s}
      change s ∈ neighbors G A at hs
      rw [hu,mem_singleton] at hs
      rwa [hs]
    rw [List.mem_append,all,List.mem_singleton]
    have ha := disjoint_right.mp disj hs
    unfold L
    rw [eqS]
    simp only [mem_sdiff,mem_univ,mem_union,mem_singleton,true_and]
    grind
  have total : L.card + 3 = Fintype.card V := by
    have h := card_le_univ (A ∪ S)
    change S.card = 1 at one
    rw [card_union_of_disjoint disj] at h
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint disj]
    omega
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup nodup] at le
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nodup] at budget
  have final : price G (neighbors G A) F (ys ++ [s]) + 2 ≤ Fintype.card V / 2 := by
    rw [exit]
    omega
  generalize hy : ys ++ [s] = zs at more cov final
  cases zs with
  | nil => simp at hy
  | cons u vs => exact word H u vs more cov final

end OpenList

namespace Surplus

private theorem single_step {v a b : V}
    (bad : F.c b a + 2 ≤ F.c v a + F.c b v) :
    F.c b a + F.c v b ≤ F.c v a := by
  by_cases eq : v = b
  · subst v
    rw [F.diag,add_zero]
  have := F.pair v b eq
  omega

/-- A failed insertion at each step would force a drop of at least the
total cost in the directed distance to v. -/
private theorem no_single (F : Costs V) (u z v : V) (vs : List V)
    (bad : ¬ ∃ ys : List V, ys.length = vs.length + 1 ∧
      (∀ t, t ∈ ys ↔ t = v ∨ t ∈ vs) ∧ F.cost u z ys ≤ F.cost u z vs + 1) :
    F.cost u z vs + F.c v z ≤ F.c v u := by
  induction vs generalizing u with
  | nil =>
    apply single_step
    by_contra! h
    exact bad ⟨[v],rfl,by simp,by simp only [Costs.cost]; omega⟩
  | cons y ys ih =>
    have h : F.c y u + F.c v y ≤ F.c v u := by
      apply single_step
      by_contra! h
      exact bad ⟨v :: y :: ys,rfl,by simp,by simp only [Costs.cost]; omega⟩
    have tail := ih y (by
      rintro ⟨xs,len,mem,price⟩
      exact bad ⟨y :: xs,by simp [len],by simp only [List.mem_cons,mem]; tauto,
        by simp only [Costs.cost]; omega⟩)
    rw [Costs.cost]
    omega

/-- Any letter can be inserted into a positive closed tour for at
most one additional unit. -/
theorem insert_single (F : Costs V) (U : Tour V) (pos : 0 < U.price F) (v : V) :
    ∃ W : Tour V, W.nodes.length = U.nodes.length + 1 ∧
      (∀ t, t ∈ W.nodes ↔ t = v ∨ t ∈ U.nodes) ∧ W.price F ≤ U.price F + 1 := by
  by_contra bad
  have h := no_single F U.root U.root v U.tail (by
    rintro ⟨ys,len,mem,price⟩
    exact bad ⟨⟨U.root,ys⟩,by simp [Tour.nodes,len],
      by simp only [Tour.nodes,List.mem_cons,mem]; tauto,price⟩)
  unfold Tour.price at pos
  omega

variable [DecidableEq V] [Fintype V]

private theorem from_univ {w : List V} {k : ℕ} (hw : OnSet G univ k w) (hk : 0 < k) :
    (∀ v, w.count v = k) ∧ Represents G w := by
  have hc := fun v => hw.copies v (mem_univ _)
  refine ⟨hc,fun v => List.count_pos_iff.mp (by rw [hc]; exact hk),?_⟩
  intro u v hne
  rw [← alternates_iff hne,hw.adj u (mem_univ _) v (mem_univ _) hne]

private theorem isolate (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V)
    (isolated : ∀ y, ¬ G.Adj x y) (whole : R = univ \ {x})
    (U : Tour V) (un : U.nodes.Nodup) (size : 2 ≤ U.nodes.length)
    (sub : U.nodes.toFinset ⊆ R) (cheap : 2*U.price D.costs ≤ U.nodes.length)
    (rest : MatchingOn G (R \ U.nodes.toFinset) mate) :
    ∃ out : List V, (∀ y, out.count y = Fintype.card V / 2) ∧ Represents G out := by
  let P := U.nodes.toFinset
  let k := Fintype.card V / 2
  have hk : 2 ≤ k := by unfold k; omega
  have pc : P.card = U.nodes.length := List.toFinset_card_of_nodup un
  have le : P.card ≤ R.card := card_le_card sub
  have nx : x ∉ R := by simp [whole]
  have nx' : x ∉ P := fun he => nx (sub he)
  have count : R.card + 1 = Fintype.card V := by
    rw [whole,card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
    omega
  obtain ⟨m,hm⟩ := rest.even
  rw [card_sdiff_of_subset sub] at hm
  change R.card - P.card = m + m at hm
  change MatchingOn G (R \ P) mate at rest
  by_cases even : Even P.card
  · obtain ⟨r,hr⟩ := even
    have bal : D.Balanced P := by
      refine ⟨U.root,U.tail,r,fun _ => List.mem_toFinset,by omega,?_,?_⟩
      · change U.nodes.length = 2*r
        omega
      change U.price D.costs ≤ r
      omega
    have closed : SemiTransitive.Closed G R := by
      intro u _ v e
      rw [whole]
      exact mem_sdiff.mpr ⟨mem_univ _,fun hv =>
        isolated u ((mem_singleton.mp hv) ▸ e.symm)⟩
    have eq : P ∪ (R \ P) = R := union_sdiff_of_subset sub
    obtain ⟨w,hw⟩ := bal.finish rest (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
      (by rwa [eq]) hk (by rw [eq]; unfold k; omega)
    rw [eq] at hw
    obtain ⟨a,ha⟩ := D.pad (S := {x}) x [] (by simp) (k := k) (by simp [Costs.cost,D.costs.diag])
    have hd : Disjoint R {x} := disjoint_singleton_right.mpr nx
    have word := hw.concat ha hd closed hk
    rw [whole,sdiff_union_of_subset (subset_univ _)] at word
    exact ⟨_,from_univ word (by omega)⟩
  have odd : P.card = 2*(P.card/2)+1 := by
    have neq : P.card ≠ P.card/2 + P.card/2 := fun h => even ⟨_,h⟩
    omega
  obtain ⟨W,len,mem,price⟩ := insert_single D.costs U (Tour.price_pos D.costs U size un) x
  have bal : D.Balanced (insert x P) := by
    refine ⟨W.root,W.tail,P.card/2+1,?_,?_,?_,?_⟩
    · intro t
      change t ∈ insert x P ↔ t ∈ W.nodes
      rw [mem_insert,mem]
      simp [P]
    · rw [card_insert_of_notMem nx']
      omega
    · change W.nodes.length = _
      omega
    change W.price D.costs ≤ _
    omega
  have hd : Disjoint (insert x P) (R \ P) := by
    rw [disjoint_insert_left]
    exact ⟨fun h => nx (mem_sdiff.mp h).1,disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha⟩
  have eq : insert x P ∪ (R \ P) = univ := by
    rw [insert_union,union_sdiff_of_subset sub,whole,insert_sdiff_self_of_mem (mem_univ _)]
  obtain ⟨w,hw⟩ := bal.finish rest hd (by rw [eq]; simp [SemiTransitive.Closed]) hk
    (by rw [eq,card_univ]; unfold k; omega)
  rw [eq] at hw
  exact ⟨w,from_univ hw (by omega)⟩

/-- All surplus-one cases with a nonempty remainder. -/
theorem Optimum.one_nonempty (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1)
    (ne : (univ \ (A ∪ neighbors G A)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases large : 2 ≤ (neighbors G A).card
  · exact h.one_open one large ne D hn
  obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
  by_cases has : (neighbors G A).Nonempty
  · rcases h.one_normalized one has D hn with word|⟨_,norm⟩
    · exact word
    have := card_pos.mpr has
    exact OpenList.single_neighbor norm (by omega) (by omega) ne cs odd unique sub rest
  have emp := not_nonempty_iff_eq_empty.mp has
  have size : A.card = 1 := by simpa [emp] using one
  obtain ⟨x,hx⟩ := card_eq_one.mp size
  have alone (y) (e : G.Adj x y) : False :=
    has ⟨y,mem_neighbors.mpr ⟨x,by simp [hx],e⟩⟩
  obtain ⟨U,un,len,inside,price,paired⟩ := OpenList.initial_tour D ne cs odd unique sub rest
  exact isolate D hn alone (by rw [emp,union_empty,hx]) U un len inside price paired

end Surplus
end
end KitaevTours
