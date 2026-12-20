import Conjectures.KitaevOpenWord
import Conjectures.KitaevOpenExtend

/-!
# Cutting a cheap tour and completing an open list

Remove a positive step of a tour outside the independent set and its
neighborhood. An exit into the neighborhood costs zero, preserving the
saving of one. The list extension then absorbs all remaining vertices.
-/

namespace KitaevTours.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {A S R : Finset V} {T : Tour V} {mate : V → V}

private theorem cost_concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem rotate (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂ := [x])

/-- Split a closed walk into a remaining search segment and a return
segment. Search the first segment for a positive step. -/
private theorem split_positive (F : Costs V) (u z : V) (vs ws : List V)
    (pos : 0 < F.cost u z vs) :
    ∃ x y xs, ((x :: xs) ++ [y]).Perm (u :: (vs ++ z :: ws)) ∧
      F.cost x y xs + 1 ≤ F.cost u z vs + F.cost z u ws := by
  induction vs generalizing u ws with
  | nil => exact ⟨z,u,ws,rotate u (z :: ws),by omega⟩
  | cons v vs ih =>
    rw [Costs.cost] at pos ⊢
    by_cases step : 0 < F.c v u
    · refine ⟨v,u,vs ++ z :: ws,rotate u (v :: (vs ++ z :: ws)),?_⟩
      rw [cost_concat]
      omega
    obtain ⟨x,y,xs,perm,le⟩ := ih v (ws ++ [u]) (by omega)
    rw [cost_concat F z u v ws [],Costs.cost] at le
    refine ⟨x,y,xs,perm.trans ?_,by omega⟩
    simpa only [List.cons_append,List.append_assoc] using rotate u (v :: (vs ++ z :: ws))

private theorem open_tour (F : Costs V) (T : Tour V) (pos : 0 < T.price F) :
    ∃ x y xs, ((x :: xs) ++ [y]).Perm T.nodes ∧ F.cost x y xs + 1 ≤ T.price F := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [Tour.price,Costs.cost,F.diag] at pos
  | cons v vs =>
    change 0 < F.c v u + F.cost v u vs at pos
    by_cases step : 0 < F.c v u
    · exact ⟨v,u,vs,rotate u (v :: vs),by
        change _ ≤ F.c v u + F.cost v u vs
        omega⟩
    obtain ⟨x,y,xs,perm,le⟩ := split_positive F v u vs [] (by omega)
    refine ⟨x,y,xs,perm.trans (rotate u (v :: vs)),?_⟩
    change _ ≤ F.c v u + F.cost v u vs
    rw [Costs.cost] at le
    omega

private theorem price_exit (G : SimpleGraph V) (S : Finset V) (F : Costs V)
    (x y w : V) (xs : List V) (out : ∀ v ∈ (x :: xs) ++ [y], v ∉ S)
    (zero : F.c w y = 0) :
    price G S F (((x :: xs) ++ [y]) ++ [w]) = F.cost x y xs := by
  induction xs generalizing x with
  | nil =>
    have hx := out x (by simp)
    have hy := out y (by simp)
    simp [price,cost,step,hx,hy,zero,Costs.cost]
  | cons v vs ih =>
    have hx := out x (by simp)
    have tail := ih v (fun u hu => out u (List.mem_cons_of_mem _ hu))
    change cost G S F v ((vs ++ [y]) ++ [w]) = F.cost v y vs at tail
    change step G S F x v + cost G S F v ((vs ++ [y]) ++ [w]) =
      F.c v x + F.cost v y vs
    rw [tail]
    simp [step,hx]

/-- Delete a positive step and append the zero-cost exit. -/
theorem cut (G : SimpleGraph V) (S : Finset V) (F : Costs V) (T : Tour V)
    (outside : ∀ x ∈ T.nodes, x ∉ S)
    (exit : ∀ x ∈ T.nodes, ∃ w ∈ S, F.c w x = 0) (pos : 0 < T.price F) :
    ∃ (xs : List V) (w : V), xs.Perm T.nodes ∧ w ∈ S ∧
      price G S F (xs ++ [w]) + 1 ≤ T.price F := by
  obtain ⟨x,y,xs,perm,le⟩ := open_tour F T pos
  obtain ⟨w,hw,z⟩ := exit y (perm.mem_iff.mp (by simp))
  refine ⟨_,w,perm,hw,?_⟩
  rwa [price_exit G S F x y w xs (fun v hv => outside v (perm.mem_iff.mp hv)) z]

/-- Join the one or two surviving good tours, keeping the half-price
budget on precisely their vertices. -/
private theorem cheap_reduced {xs : List V} (h : Tour.Reduced F xs) :
    ∃ U : Tour V, U.nodes.Perm xs ∧ 2 ≤ U.nodes.length ∧ 2*U.price F ≤ U.nodes.length := by
  rcases h with ⟨U,a,hu,p⟩|⟨U,W,a,b,hu,hw,p⟩
  · have := hu.positive
    have := hu.cheap
    have := hu.size
    exact ⟨U,p,by omega,by omega⟩
  have lu : 2 ≤ U.nodes.length := by rw [hu.size]; have := hu.positive; omega
  have lw : 2 ≤ W.nodes.length := by rw [hw.size]; have := hw.positive; omega
  obtain ⟨Z,hz,price⟩ := Tour.pair_rule F U W lu lw hw.unique
  have len := hz.length_eq
  rw [List.length_append,hu.size,hw.size] at len
  have := hu.cheap
  have := hw.cheap
  exact ⟨Z,hz.trans p,by omega,by omega⟩

variable [DecidableEq V]

theorem remove_pair (matching : MatchingOn G R mate) {x : V} (hx : x ∈ R) :
    MatchingOn G (R \ {x,mate x}) mate := by
  have inv := (matching x hx).2.1
  intro v hv
  obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
  obtain ⟨hm,hi,ha⟩ := matching v hv'
  refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,ha⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (h₁|h₂)
  · exact hn (.inr (hi.symm.trans (congrArg mate h₁)))
  exact hn (.inl (hi.symm.trans ((congrArg mate h₂).trans inv)))

/-- Seed the list with all odd cycles if any exist, and with a single
matching edge otherwise. -/
theorem initial_tour (D : SemiTransitive G) (ne : R.Nonempty)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (inside : (cs.flatMap Tour.nodes).toFinset ⊆ R)
    (matching : MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ U : Tour V, U.nodes.Nodup ∧ 2 ≤ U.nodes.length ∧ U.nodes.toFinset ⊆ R ∧
      2*U.price D.costs ≤ U.nodes.length ∧ MatchingOn G (R \ U.nodes.toFinset) mate := by
  by_cases empty : cs = []
  · subst cs
    simp only [List.flatMap_nil,List.toFinset_nil,sdiff_empty] at matching
    obtain ⟨x,hx⟩ := ne
    obtain ⟨hy,_,e⟩ := matching x hx
    refine ⟨⟨x,[mate x]⟩,by simp [Tour.nodes,e.ne],by simp [Tour.nodes],?_,?_,?_⟩
    · simpa [Tour.nodes] using (insert_subset hx (singleton_subset_iff.mpr hy))
    · change 2*(D.costs.c (mate x) x + D.costs.c x (mate x)) ≤ 2
      rw [(D.pair_iff _ _ e.ne.symm).mpr e.symm]
    simpa [Tour.nodes] using remove_pair matching hx
  obtain ⟨U,p,len,price⟩ := cheap_reduced (Tour.reduce_cycles D cs empty odd unique)
  refine ⟨U,p.nodup_iff.mpr unique,len,?_,price,?_⟩
  · rwa [List.toFinset_eq_of_perm _ _ p]
  rwa [List.toFinset_eq_of_perm _ _ p]

variable [Fintype V]

omit [DecidableEq V] in
theorem separated (H : Normalized G A D.costs F) : Disjoint A (neighbors G A) := by
  refine disjoint_left.mpr fun x hx he => ?_
  obtain ⟨a,ha,e⟩ := mem_neighbors.mp he
  have := H.between a ha x hx e.ne
  have := H.source a ha x e
  omega

/-- The open-list bound with a nonempty complement. Only the lower
bound on the surplus, the normalized costs, and the complementary
partition are required. -/
theorem finish (H : Normalized G A D.costs F)
    (hs : 2 ≤ (neighbors G A).card) (surplus : (neighbors G A).card < A.card)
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
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs' => h (mem_union_right _ hs')⟩
  obtain ⟨U,un,size,sub,cheap,rest⟩ := initial_tour D ne cs odd unique inside matching
  have contained (x) (hx : x ∈ U.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  have pos := Tour.price_pos F U size un
  obtain ⟨xs,w,p,hw,bound⟩ := cut G S F U (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) pos
  rw [H.tours U (fun x hx => (contained x hx).1)] at bound
  have eq := List.toFinset_eq_of_perm _ _ p
  rw [← eq] at rest sub
  change xs.toFinset ⊆ L at sub
  have nodup := p.nodup_iff.mpr un
  have len := p.length_eq
  have hd (x) (hx : x ∈ xs) := (part x (sub (List.mem_toFinset.mpr hx))).2
  have hc : price G S F (xs ++ [w]) + 1 ≤ (xs.length + 1) / 2 := by omega
  have hr (x) (hx : x ∈ L \ xs.toFinset) : x ∉ S ∧ x ∉ xs := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    exact ⟨(part x hl).2,fun he => hn (List.mem_toFinset.mpr he)⟩
  obtain ⟨ys,uy,cover,budget⟩ := extend H.graph hs hw nodup hd hc rest hr
  have all (x) : x ∈ ys ↔ x ∉ A := by
    rw [cover]
    constructor
    · rintro (hx|hx|hx)
      · exact disjoint_right.mp disj hx
      · exact (part x (sub (List.mem_toFinset.mpr hx))).1
      exact (part x (mem_sdiff.mp hx).1).1
    intro ha
    by_cases h : x ∈ S
    · exact .inl h
    by_cases e : x ∈ xs
    · exact .inr (.inl e)
    exact .inr (.inr (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,fun he => (mem_union.mp he).elim ha h⟩,fun he => e (List.mem_toFinset.mp he)⟩))
  have total : A.card + S.card + L.card = Fintype.card V := by
    have hc' := card_le_univ (A ∪ S)
    rw [card_union_of_disjoint disj] at hc'
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint disj]
    omega
  have card : xs.length + (L \ xs.toFinset).card = L.card := by
    have le := card_le_card sub
    rw [List.toFinset_card_of_nodup nodup] at le
    change xs.length ≤ L.card at le
    rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nodup]
    omega
  change S.card < A.card at surplus
  change price G S F ys + 2 ≤ S.card + (xs.length + (L \ xs.toFinset).card + 1) / 2 at budget
  have ok : price G S F ys + 2 ≤ Fintype.card V / 2 := by omega
  cases ys with
  | nil => exact (List.not_mem_nil ((cover w).mpr (.inl hw))).elim
  | cons u vs => exact word H u vs uy all ok

end
end KitaevTours.OpenList

namespace KitaevTours.Surplus
open Finset

/-- At surplus one this settles the case of at least two neighbors
and a nonempty remainder, without a connectivity assumption. -/
theorem Optimum.one_open {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (h : Optimum G X) (one : X.card = (neighbors G X).card + 1)
    (hs : 2 ≤ (neighbors G X).card) (ne : (univ \ (X ∪ neighbors G X)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases h.one_normalized one (card_pos.mp (by omega)) D hn with word|⟨_,norm⟩
  · exact word
  obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
  exact OpenList.finish norm hs (by omega) ne cs odd unique sub rest

end KitaevTours.Surplus
