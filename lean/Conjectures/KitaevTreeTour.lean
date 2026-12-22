import Conjectures.KitaevForest

/-!
# Finishing the good-tour outcome of an alternating tree

One additional good tour can be combined with a partition into edges and
odd graph cycles. The tour's closing step need not be a graph edge.
-/

namespace KitaevTours
open Finset Obstruction
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {D : SemiTransitive G} {T : Tour V} {k : ℕ} {xs : List V}

omit [DecidableEq V] in
/-- Add a good tour before reducing the odd graph cycles. -/
theorem Tour.Good.reduce (h : Tour.Good D.costs T k) (cs : List (Tour V))
    (odd : ∀ C ∈ cs, C.OddCycle G) (unique : (T.nodes ++ cs.flatMap Tour.nodes).Nodup) :
    Tour.Reduced D.costs (T.nodes ++ cs.flatMap Tour.nodes) := by
  by_cases empty : cs = []
  · subst cs
    exact .inl ⟨T,k,h,by simp⟩
  rcases Tour.reduce_cycles D cs empty odd (List.nodup_append'.mp unique).2.1 with
    ⟨S,a,hs,p⟩|⟨S,U,a,b,hs,hu,p⟩
  · exact .inr ⟨T,S,k,a,h,hs,(List.Perm.refl _).append p⟩
  have perm : (T.nodes ++ S.nodes ++ U.nodes).Perm (T.nodes ++ cs.flatMap Tour.nodes) := by
    rw [List.append_assoc]
    exact (List.Perm.refl _).append p
  obtain ⟨W,hw,hg⟩ := Tour.triple_good h hs hu (perm.nodup_iff.mpr unique)
  exact .inl ⟨W,_,hg,hw.trans perm⟩

variable [Fintype V] {mate : V → V}

/-- Finish either possible result of the triple joins. With two tours
the matching on the remaining vertices implies that the order is even. -/
theorem Tour.Reduced.word (h : Tour.Reduced D.costs xs) (hn : 4 ≤ Fintype.card V)
    (unique : xs.Nodup) (matching : MatchingOn G (univ \ xs.toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases h with ⟨U,a,hu,p⟩|⟨U,W,a,b,hu,hw,p⟩
  · have cand : Candidate G mate D.costs U a := by
      refine ⟨?_,hu,?_⟩
      · intro x y hne
        rw [Link,add_comm]
        exact D.pair_iff x y hne
      rwa [List.toFinset_eq_of_perm _ _ p]
    exact cand.word D hn
  have lu : 2 ≤ U.nodes.length := by rw [hu.size]; have := hu.positive; omega
  have lw : 2 ≤ W.nodes.length := by rw [hw.size]; have := hw.positive; omega
  obtain ⟨Z,hz,price⟩ := Tour.pair_rule D.costs U W lu lw hw.unique
  have perm := hz.trans p
  have len := p.length_eq
  rw [List.length_append,hu.size,hw.size] at len
  have size : xs.toFinset.card = 2*(a+b+1) := by
    rw [List.toFinset_card_of_nodup unique]
    omega
  have balance : D.Balanced xs.toFinset := by
    refine ⟨Z.root,Z.tail,a+b+1,?_,size,?_,?_⟩
    · intro x
      rw [List.mem_toFinset]
      exact perm.mem_iff.symm
    · have hlen := perm.length_eq
      rw [Tour.nodes,List.length_cons] at hlen
      omega
    change Z.price D.costs ≤ a+b+1
    have := hu.cheap
    have := hw.cheap
    omega
  have eq := union_sdiff_of_subset (subset_univ xs.toFinset)
  have budget : (xs.toFinset ∪ (univ \ xs.toFinset)).card ≤ 2*(Fintype.card V / 2) := by
    obtain ⟨m,hm⟩ := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at hm
    have sub := card_le_univ xs.toFinset
    rw [eq,card_univ]
    omega
  obtain ⟨out,word⟩ := balance.finish matching
    (disjoint_left.mpr fun _ hx hr => (mem_sdiff.mp hr).2 hx)
    (by rw [eq]; simp [SemiTransitive.Closed]) (by omega) budget
  rw [eq] at word
  have hc := fun x => word.copies x (mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,word.adj x (mem_univ x) y (mem_univ y) hne]

/-- A good tour and a matching in A, with a partition into odd cycles
and edges on its complement, give the half-order bound. -/
theorem Tour.Good.word {A : Finset V} {f : V → V}
    (h : Tour.Good D.costs T k) (hn : 4 ≤ Fintype.card V)
    (inside : T.nodes.toFinset ⊆ A) (paired : MatchingOn G (A \ T.nodes.toFinset) f)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (outside : (cs.flatMap Tour.nodes).toFinset ⊆ univ \ A)
    (rest : MatchingOn G ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  have all : (T.nodes ++ cs.flatMap Tour.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨h.unique,unique,?_⟩
    intro x hx hx'
    exact (mem_sdiff.mp (outside (List.mem_toFinset.mpr hx'))).2 (inside (List.mem_toFinset.mpr hx))
  have hd : Disjoint (A \ T.nodes.toFinset) ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) :=
    disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (mem_sdiff.mp hx).1
  obtain ⟨m,hm⟩ := MatchingOn.join hd ⟨f,paired⟩ ⟨mate,rest⟩
  refine (h.reduce cs odd all).word hn all (mate := m) ?_
  have eq : univ \ (T.nodes ++ cs.flatMap Tour.nodes).toFinset =
      (A \ T.nodes.toFinset) ∪ ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) := by
    rw [List.toFinset_append]
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∈ A := fun hx => inside hx
    have h₂ : x ∈ (cs.flatMap Tour.nodes).toFinset → x ∉ A := fun hx =>
      (mem_sdiff.mp (outside hx)).2
    simp only [mem_sdiff,mem_union,mem_univ]
    tauto
  rwa [eq]

namespace Surplus

/-- In the surplus-one case, only the simultaneous-source outcome of
the tree argument remains after the good-tour construction. -/
theorem Optimum.one_reduction {X : Finset V} (h : Optimum G X)
    (one : X.card = (neighbors G X).card + 1) (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  rcases h.one D one with ⟨_,_,good,inside,_,paired⟩|potentials
  · obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
    exact .inl (good.word hn inside paired cs odd unique sub rest)
  exact .inr potentials

/-- The potential shift preserves the entire graph and all tour prices.
The independent letters become sources in the zero-cost order. -/
structure SourceMatrix (G : SimpleGraph V) (A : Finset V) (D E : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (E.c x y + E.c y x = 1 ↔ G.Adj x y)
  tours : ∀ U : Tour V, U.price E = U.price D
  incoming : ∀ a ∈ A, ∀ y, a ≠ y → 1 ≤ E.c a y
  outgoing : ∀ a ∈ A, ∀ y, G.Adj a y → E.c y a = 0
  between : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E.c b a = 1

omit [DecidableEq V] [Fintype V] in
/-- A legal change of origin preserves pair sums and every closed tour. -/
theorem shift_matrix (D : Costs V) (h : V → ℤ)
    (legal : ∀ x y, 0 ≤ (D.c x y : ℤ) - h y + h x) :
    ∃ E : Costs V, (∀ x y, (E.c x y : ℤ) = (D.c x y : ℤ) - h y + h x) ∧
      (∀ x y, E.c x y + E.c y x = D.c x y + D.c y x) ∧
      ∀ U : Tour V, U.price E = U.price D := by
  let c (x y) := ((D.c x y : ℤ) - h y + h x).toNat
  have cost (x y) : (c x y : ℤ) = (D.c x y : ℤ) - h y + h x := by
    exact Int.toNat_of_nonneg (legal x y)
  have pair (x y) : c x y + c y x = D.c x y + D.c y x := by
    have := cost x y
    have := cost y x
    omega
  let E : Costs V := {
    c := c
    diag := fun x => by have := cost x x; rw [D.diag] at this; omega
    tri := fun x y z => by
      have := cost x z
      have := cost x y
      have := cost y z
      have := D.tri x y z
      omega
    pair := fun x y hxy => by rw [pair]; exact D.pair x y hxy }
  refine ⟨E,cost,pair,?_⟩
  have walk (x z) (vs : List V) :
      (E.cost x z vs : ℤ) + h x = (D.cost x z vs : ℤ) + h z := by
    induction vs generalizing x with
    | nil =>
      change (c z x : ℤ) + h x = (D.c z x : ℤ) + h z
      rw [cost]
      omega
    | cons v vs ih =>
      change ((c v x + E.cost v z vs : ℕ) : ℤ) + h x =
        ((D.c v x + D.cost v z vs : ℕ) : ℤ) + h z
      have := cost v x
      have := ih v
      omega
  intro U
  have := walk U.root U.root U.tail
  unfold Tour.price
  omega

omit [DecidableEq V] [Fintype V] in
theorem source_shift {A : Finset V} (D : SemiTransitive G) (ne : A.Nonempty)
    (g : V → ℤ) (pot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (D.costs.c b a : ℤ) = 1 + g a - g b) :
    ∃ E : Costs V, SourceMatrix G A D.costs E := by
  choose p hp high using fun v =>
    A.exists_max_image (fun a => g a - (D.costs.c v a : ℤ)) ne
  let h (v) := g (p v) - (D.costs.c v (p v) : ℤ)
  have lower (v a) (ha : a ∈ A) : g a - (D.costs.c v a : ℤ) ≤ h v := high v a ha
  have fixed (a) (ha : a ∈ A) : h a = g a := by
    unfold h
    by_cases e : p a = a
    · rw [e,D.costs.diag]
      simp
    have hl := lower a a ha
    rw [D.costs.diag] at hl
    unfold h at hl
    have eq := pot _ (hp a) _ ha e
    omega
  have legal (x y) : 0 ≤ (D.costs.c x y : ℤ) - h y + h x := by
    have hy := lower x _ (hp y)
    have tr := D.costs.tri x y (p y)
    unfold h at hy ⊢
    omega
  obtain ⟨E,cost,pair,tours⟩ := shift_matrix D.costs h legal
  have incoming (a) (ha : a ∈ A) (v) (hv : a ≠ v) : 1 ≤ E.c a v := by
    have hc := cost a v
    rw [fixed _ ha] at hc
    unfold h at hc
    by_cases e : p v = a
    · rw [e] at hc
      have := D.costs.pair a v hv
      omega
    have := pot _ (hp v) _ ha e
    have := D.costs.tri a v (p v)
    omega
  refine ⟨E,?_,tours,incoming,?_,?_⟩
  · intro x y hxy
    rw [pair,D.pair_iff x y hxy]
  · intro a ha y e
    have := incoming a ha y e.ne
    have := (pair a y).trans ((D.pair_iff a y e.ne).mpr e)
    omega
  intro a ha b hb ne'
  have he := cost b a
  rw [fixed _ ha,fixed _ hb,pot a ha b hb ne'] at he
  omega

theorem Optimum.one_sources {X : Finset V} (h : Optimum G X)
    (one : X.card = (neighbors G X).card + 1) (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ E : Costs V, SourceMatrix G X D.costs E := by
  rcases h.one_reduction one D hn with word|⟨g,pot⟩
  · exact .inl word
  exact .inr (source_shift D (card_pos.mp (by omega)) g pot)

end Surplus
end
end KitaevTours
