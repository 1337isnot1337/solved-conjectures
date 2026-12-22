import Conjectures.KitaevMatching

/-! Pad a tour realization to a prescribed multiplicity and concatenate
the resulting words on disjoint unions of connected components. -/

namespace KitaevTours

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {w : List V} {S T : Finset V} {k : ℕ}

theorem alternates_filter (p : V → Bool) (hx : p x) (hy : p y) :
    Alternates x y (w.filter p) ↔ Alternates x y w := by
  constructor
  · intro h a b c he
    have := h (a.filter p) (b.filter p) (c.filter p) (by rw [he]; simp)
    simpa only [List.count_filter hx,List.count_filter hy] using this
  · intro h a b c he
    obtain ⟨ab',c',hw,hab,hc⟩ := List.filter_eq_append_iff.mp he
    obtain ⟨a',b',he',ha,hb⟩ := List.filter_eq_append_iff.mp hab
    rw [← hb,List.count_filter hx,List.count_filter hy]
    exact h a' b' c' (by rw [hw,he'])

structure OnSet (G : SimpleGraph V) (S : Finset V) (k : ℕ) (w : List V) : Prop where
  inside : ∀ x ∈ w, x ∈ S
  copies : ∀ x ∈ S, w.count x = k
  adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (Alternates x y w ↔ G.Adj x y)

theorem SemiTransitive.pad [Fintype V] (D : SemiTransitive G) (u : V) (vs : List V)
    (cover : ∀ v ∈ S, v ∈ u :: vs) (budget : D.costs.cost u u vs ≤ k) :
    ∃ w : List V, OnSet G S k w := by
  obtain ⟨a,ha,hv⟩ := D.costs.realize u u vs 0
  obtain ⟨b,hb⟩ := D.costs.walk (D.costs.legal_point u (0 + D.costs.cost u u vs))
    (D.costs.legal_point u k) (by intro x; unfold Costs.point; omega)
  have h := D.costs.join ha hb
  have visit : ∀ x ∈ S, D.costs.Visits (D.costs.point u 0) (a ++ b) x := by
    intro x hx
    obtain ⟨p,q,t,he,hp⟩ := hv x (cover x hx)
    exact ⟨p,q ++ b,t,by rw [he,List.append_assoc],hp⟩
  let keep := fun x => decide (x ∈ S)
  have ok : ∀ x ∈ S, keep x := fun _ hx => decide_eq_true hx
  refine ⟨(a ++ b).filter keep,fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_,?_⟩
  · intro x hx
    rw [List.count_filter (ok x hx)]
    simpa [Costs.after, Costs.point] using congrFun h.1 x
  · intro x hx y hy hne
    rw [alternates_filter keep (ok x hx) (ok y hy),← D.pair_iff x y hne]
    refine ⟨fun hxy => ?_,D.costs.edge_alternates h x y⟩
    have := D.costs.visits_force (visit x hx) (visit y hy) hxy
    have := D.costs.pair x y hne
    omega

namespace OnSet

variable {a b : List V}

private theorem project (ha : OnSet G S k a) (hb : OnSet G T k b) (hd : Disjoint S T) :
    (a ++ b).filter (fun x => decide (x ∈ S)) = a ∧
    (b ++ a).filter (fun x => decide (x ∈ S)) = a := by
  have h₁ : a.filter (fun x => decide (x ∈ S)) = a :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (ha.inside x hx)
  have h₂ : b.filter (fun x => decide (x ∈ S)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    exact fun hs => Finset.disjoint_left.mp hd hs (hb.inside x hx)
  simp only [List.filter_append, h₁, h₂, List.append_nil, List.nil_append, and_self]

theorem concat (ha : OnSet G S k a) (hb : OnSet G T k b)
    (hd : Disjoint S T) (hS : SemiTransitive.Closed G S) (hk : 2 ≤ k) :
    OnSet G (S ∪ T) k (a ++ b) := by
  have na : ∀ x ∈ T, a.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => Finset.disjoint_left.mp hd (ha.inside _ h) hx)
  have nb : ∀ x ∈ S, b.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => Finset.disjoint_left.mp hd hx (hb.inside _ h))
  constructor
  · intro x hx
    exact Finset.mem_union.mpr ((List.mem_append.mp hx).imp (ha.inside x) (hb.inside x))
  · intro x hx
    rw [List.count_append]
    rcases Finset.mem_union.mp hx with hs|ht
    · rw [ha.copies _ hs, nb _ hs, add_zero]
    · rw [hb.copies _ ht, na _ ht, zero_add]
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · rw [← alternates_filter (fun t => decide (t ∈ S)) (decide_eq_true hx) (decide_eq_true hy),
        (ha.project hb hd).1,ha.adj x hx y hy hne]
    · constructor
      · intro h
        have := (h [] a b rfl).1
        rw [ha.copies _ hx,na _ hy] at this
        omega
      · exact fun h => (Finset.disjoint_left.mp hd (hS x hx y h) hy).elim
    · constructor
      · intro h
        have := (h [] a b rfl).2
        rw [ha.copies _ hy,na _ hx] at this
        omega
      · exact fun h => (Finset.disjoint_left.mp hd (hS y hy x h.symm) hx).elim
    · rw [← alternates_filter (fun t => decide (t ∈ T)) (decide_eq_true hx) (decide_eq_true hy),
        (hb.project ha hd.symm).2,hb.adj x hx y hy hne]

end OnSet

open SemiTransitive

private theorem on_components [Fintype V] (D : SemiTransitive G) (mate : V → V)
    (inv : Function.Involutive mate) (edge : ∀ x, G.Adj x (mate x)) (hk : 2 ≤ k)
    (S : Finset V) (hS : Closed G S) (budget : S.card / 2 ≤ k) :
    ∃ a : List V, OnSet G S k a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨u,hu⟩ := hs
      obtain ⟨T,sub,ht,hT,ys,cover,hb⟩ := D.component_tour u mate inv edge S hS hu
      have hlt := Finset.sdiff_ssubset sub ⟨u,ht⟩
      have hc : Closed G (S \ T) := by
        intro x hx y hxy
        obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hS x hx y hxy, fun h => hx' (hT y h x hxy.symm)⟩
      obtain ⟨a,ha⟩ := D.pad u ys cover
        (show D.costs.cost u u ys ≤ k from by have := Finset.card_le_card sub; omega)
      obtain ⟨b,hb⟩ := ih _ hlt hc (by have := Finset.card_lt_card hlt; omega)
      have hd : Disjoint T (S \ T) :=
        Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
      exact ⟨a ++ b, by simpa only [Finset.union_sdiff_of_subset sub] using ha.concat hb hd hT hk⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨[],by constructor <;> simp⟩

/-- Every word-representable graph of order at least four with a
perfect matching admits a word with exactly ⌊n/2⌋ copies per letter.
There is no connectedness requirement. -/
theorem Represents.matched [Fintype V] (hw : Represents G w)
    (hn : 4 ≤ Fintype.card V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x)) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨out,ho⟩ := on_components hw.orientation mate inv edge
    (show 2 ≤ Fintype.card V / 2 by omega) Finset.univ (by simp [Closed]) (by simp)
  have hc := fun x => ho.copies x (Finset.mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ho.adj x (Finset.mem_univ x) y (Finset.mem_univ y) hne]

end KitaevTours
