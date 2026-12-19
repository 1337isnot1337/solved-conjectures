import Conjectures.KitaevOrientation

/-! Inserting matched edges into a tour of even length.
For each step, compare both orders of the two new vertices. The cost
terms at the step endpoints telescope along the tour. -/

namespace KitaevTours
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

namespace SemiTransitive
variable (D : SemiTransitive G) {a b : V}

private theorem expensive_step (hab : G.Adj a b) (u v : V) (s : ℕ)
    (first : D.costs.c v u + s + 2 ≤ D.costs.c a u + D.costs.c b a + D.costs.c v b)
    (second : D.costs.c v u + s + 2 ≤ D.costs.c b u + D.costs.c a b + D.costs.c v a) :
    2 * (D.costs.c v u + s) + (D.costs.c a v + D.costs.c b v) +
      (if G.Adj v a then 1 else 0) ≤ 1 + (D.costs.c a u + D.costs.c b u) := by
  have hp := (D.pair_iff a b hab.ne).mpr hab
  have ha := D.reverse_bound v a []
  have hb := D.reverse_bound v b []
  simp only [Costs.cost, List.reverse_nil, List.length_nil, edgeSteps] at ha hb
  omega

private def CanInsert (u z a b : V) (vs : List V) (s : ℕ) : Prop :=
  ∃ ys : List V, ys.length = vs.length + 2 ∧
    (∀ t, t ∈ ys ↔ t = a ∨ t = b ∨ t ∈ vs) ∧
    D.costs.cost u z ys ≤ D.costs.cost u z vs + s + 1

private theorem expensive_route (hab : G.Adj a b) (u z : V) (vs : List V) (s : ℕ)
    (bad : ¬ D.CanInsert u z a b vs s) :
    2 * (D.costs.cost u z vs + s) + (D.costs.c a z + D.costs.c b z) +
        (if ∃ x ∈ z :: vs, G.Adj x a then 1 else 0) ≤
      vs.length + 1 + (D.costs.c a u + D.costs.c b u) := by
  induction vs generalizing u with
  | nil =>
    have h := D.expensive_step hab u z s (by
      by_contra! h
      exact bad ⟨[a,b],rfl,by simp,by simp only [Costs.cost]; omega⟩) (by
      by_contra! h
      exact bad ⟨[b,a],rfl,by simp [or_comm],by simp only [Costs.cost]; omega⟩)
    simpa only [Costs.cost,List.length_nil,List.mem_singleton,exists_eq_left] using h
  | cons v vs ih =>
    have h := D.expensive_step hab u v s (by
      by_contra! h
      exact bad ⟨a :: b :: v :: vs,rfl,by simp,by simp only [Costs.cost]; omega⟩) (by
      by_contra! h
      exact bad ⟨b :: a :: v :: vs,rfl,by simp [or_left_comm],by simp only [Costs.cost]; omega⟩)
    have ht := ih v (by
      rintro ⟨ys,hlen,hmem,hcost⟩
      exact bad ⟨v :: ys,by simp [hlen],by simp only [List.mem_cons,hmem]; tauto,
        by simp only [Costs.cost]; omega⟩)
    have hi : (if ∃ x ∈ z :: v :: vs, G.Adj x a then 1 else 0 : ℕ) ≤
        (if G.Adj v a then 1 else 0) + (if ∃ x ∈ z :: vs, G.Adj x a then 1 else 0) := by
      split
      · next hlink =>
          obtain ⟨x,hx,hxa⟩ := hlink
          rcases List.mem_cons.mp hx with rfl|hx
          · rw [ite_eq_left (show ∃ y ∈ x :: vs, G.Adj y a from ⟨_,by simp,hxa⟩)]
            omega
          rcases List.mem_cons.mp hx with rfl|hx
          · rw [ite_eq_left hxa]; omega
          rw [ite_eq_left (show ∃ x ∈ z :: vs, G.Adj x a from ⟨_,by simp [hx],hxa⟩)]
          omega
      · exact Nat.zero_le _
    rw [Costs.cost,List.length_cons]
    omega

/-- If a matched edge has a link to a balanced even tour, insert the edge
in one of its two orders so the larger tour is still balanced. -/
theorem insert_edge (hab : G.Adj a b) (u : V) (vs : List V) (r : ℕ)
    (hlen : vs.length + 1 = 2 * r) (hcost : D.costs.cost u u vs ≤ r)
    (link : ∃ x ∈ u :: vs, G.Adj x a) :
    ∃ ys : List V, ys.length + 1 = 2 * (r+1) ∧
      (∀ t, t ∈ ys ↔ t = a ∨ t = b ∨ t ∈ vs) ∧ D.costs.cost u u ys ≤ r + 1 := by
  have h : D.CanInsert u u a b vs (r - D.costs.cost u u vs) := by
    by_contra bad
    have hx := D.expensive_route hab u u vs _ bad
    rw [ite_eq_left link] at hx
    omega
  obtain ⟨ys,hy,hm,hc⟩ := h
  exact ⟨ys,by omega,hm,by omega⟩

variable [DecidableEq V] [Fintype V]

def Closed (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S

private theorem extend_matching (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (A : Finset V) (hA : Closed G A)
    (u : V) (fuel : ℕ) (S : Finset V) (vs : List V) (r : ℕ)
    (hsize : Fintype.card V ≤ S.card + fuel)
    (sub : S ⊆ A) (seen : ∀ t, t ∈ S ↔ t ∈ u :: vs)
    (closed : ∀ t ∈ S, mate t ∈ S)
    (ncard : S.card = 2*r)
    (hlen : vs.length + 1 = 2*r) (hcost : D.costs.cost u u vs ≤ r) :
    ∃ T : Finset V, T ⊆ A ∧ u ∈ T ∧ Closed G T ∧
      ∃ ys : List V, (∀ v ∈ T, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ T.card / 2 := by
  induction fuel generalizing S vs r with
  | zero =>
    have heq : S = Finset.univ :=
      Finset.eq_univ_of_card S (Nat.le_antisymm (Finset.card_le_univ S) hsize)
    exact ⟨S,sub,(seen u).mpr (by simp),by simp [Closed,heq],vs,fun t => (seen t).mp,by omega⟩
  | succ fuel ih =>
    by_cases hall : Closed G S
    · exact ⟨S,sub,(seen u).mpr (by simp),hall,vs,fun t => (seen t).mp,by omega⟩
    unfold Closed at hall
    push Not at hall
    obtain ⟨x,hx,a,hadj,ha⟩ := hall
    have hb : mate a ∉ S := fun h => ha (inv a ▸ closed _ h)
    have hnew : a ∉ insert (mate a) S := by simp [ha,(edge a).ne]
    have hn : (insert a (insert (mate a) S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem hnew,Finset.card_insert_of_notMem hb]
    obtain ⟨ys,hy,hm,hc⟩ :=
      D.insert_edge (edge a) u vs r hlen hcost ⟨x,(seen x).mp hx,hadj⟩
    refine ih (insert a (insert (mate a) S)) ys (r+1) (by omega) ?_ ?_ ?_ (by omega) hy hc
    · have ha' := hA x (sub hx) a hadj
      exact Finset.insert_subset ha' (Finset.insert_subset (hA a ha' _ (edge a)) sub)
    · intro t
      simp only [Finset.mem_insert,List.mem_cons,hm,seen]
      tauto
    · intro t ht
      simp only [Finset.mem_insert] at ht ⊢
      rcases ht with rfl | rfl | ht
      · exact .inr (.inl rfl)
      · exact .inl (inv a)
      · exact .inr (.inr (closed t ht))

/-- Inside any union of components we can tour a smaller, nonempty union
using at most half its order, starting at the chosen vertex. -/
theorem component_tour (u : V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (A : Finset V) (hA : Closed G A) (hu : u ∈ A) :
    ∃ T : Finset V, T ⊆ A ∧ u ∈ T ∧ Closed G T ∧
      ∃ ys : List V, (∀ v ∈ T, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ T.card / 2 := by
  have h := (edge u).ne
  refine D.extend_matching mate inv edge A hA u (Fintype.card V) {u,mate u} [mate u] 1
    (by omega) (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (hA u hu _ (edge u)))) (by simp) ?_ (by simp [h]) rfl ?_
  · intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl
    · exact .inr rfl
    · exact .inl (inv u)
  · rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ h).mpr (edge u)]

/-- Connectedness is stated in cut form. The mate involution specifies
a perfect matching of graph edges. -/
theorem matching_tour (u : V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (cut : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → ∃ x ∈ s, ∃ a ∉ s, G.Adj x a) :
    ∃ ys : List V, (∀ v, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ Fintype.card V / 2 := by
  obtain ⟨T,_,hu,hT,ys,cover,hb⟩ :=
    D.component_tour u mate inv edge Finset.univ (by simp [Closed]) (Finset.mem_univ u)
  have hall : T = Finset.univ := by
    by_contra h
    obtain ⟨x,hx,a,ha,hxa⟩ := cut T ⟨u,hu⟩ h
    exact ha (hT x hx a hxa)
  subst T
  exact ⟨ys,fun t => cover t (Finset.mem_univ t),by simpa using hb⟩

end SemiTransitive

/-- The half-order bound for a connected graph with a perfect matching,
starting with any representing word. -/
theorem Represents.perfect_matching [DecidableEq V] [Fintype V] [Nontrivial V]
    {w : List V} (hw : Represents G w)
    (mate : V → V) (inv : Function.Involutive mate) (edge : ∀ x, G.Adj x (mate x))
    (cut : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → ∃ x ∈ s, ∃ a ∉ s, G.Adj x a) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  let D := hw.orientation
  obtain ⟨ys,cover,hb⟩ := D.matching_tour u mate inv edge cut
  obtain ⟨out,hm,ha⟩ := D.costs.tour_word u ys cover
  have hp := D.costs.cost_pos u ys cover
  refine ⟨_,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ha x y hne,D.pair_iff x y hne]

end
end KitaevTours
