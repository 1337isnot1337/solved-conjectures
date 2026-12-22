import Conjectures.KitaevEvenRemaining

/-! Finish at even order after the four-letter reduction. With one
free letter, the outside has odd order and pays for its insertion. -/

namespace KitaevTours.Surplus
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X R : Finset V} {x : V} {k : ℕ}

omit [Fintype V] in
theorem Portions.extra (h : Portions D R) (odd : R.card % 2 = 1) (fresh : x ∉ R) :
    D.EvenCover (insert x R) := by
  cases h with
  | even e => have := e.even; omega
  | @odd T m S g dj e =>
    have big : 2 ≤ T.nodes.length := by have := g.positive; rw [g.size]; omega
    obtain ⟨W,len,mem,cost⟩ := insert_single D.costs T (Tour.price_pos _ T big g.unique) x
    rw [mem_union,not_or] at fresh
    have bal : D.Balanced (insert x T.nodes.toFinset) := by
      refine ⟨W.root,W.tail,m+1,?_,?_,?_,?_⟩
      · intro y
        change _ ↔ y ∈ W.nodes
        rw [mem_insert,List.mem_toFinset,mem]
      · rw [card_insert_of_notMem fresh.1,List.toFinset_card_of_nodup g.unique,g.size]
        omega
      · change W.nodes.length = _
        rw [len,g.size]
        omega
      change W.price D.costs ≤ _
      exact cost.trans (Nat.add_le_add_right g.cheap _)
    rw [← insert_union]
    exact .join (disjoint_insert_left.mpr ⟨fresh.2,dj⟩) (.balanced bal) e

theorem Terminal.pair_rest (h : Terminal D X) (one : X.card = (neighbors G X).card + 1) :
    ∃ x ∈ X, D.EvenCover ((X ∪ neighbors G X) \ {x}) := by
  obtain ⟨f,inj,edges⟩ := h.matching
  have forest := forest_of_matching h.strict inj edges
  have n := forest.size
  obtain ⟨r,eq⟩ := card_eq_one.mp (show (X \ univ.image f).card = 1 by omega)
  rw [eq] at forest
  obtain ⟨g,p⟩ := forest.routes D h.toStage.disjoint
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨vs,_,_,_,_,single,_,_,_,m,pairs⟩ := p x hx x hx
  refine ⟨x,hx,.matching D (mate:=m) ?_⟩
  simpa only [single rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq]
    using pairs

theorem Terminal.cover (h : Terminal D X) (small : X.card ≤ (neighbors G X).card + 1)
    (part : Portions D (univ \ (X ∪ neighbors G X))) (even : Fintype.card V = 2*k) :
    Portions D univ := by
  let A := X ∪ neighbors G X
  have size : A.card = X.card + (neighbors G X).card :=
    card_union_of_disjoint h.toStage.disjoint
  by_cases one : X.card = (neighbors G X).card + 1
  · obtain ⟨x,hx,rest⟩ := h.pair_rest one
    have ax : x ∈ A := mem_union_left _ hx
    have odd : (univ \ A).card % 2 = 1 := by
      have := card_le_univ A
      rw [card_sdiff_of_subset (subset_univ A),card_univ]
      omega
    have extra := part.extra odd (show x ∉ univ \ A from fun m => (mem_sdiff.mp m).2 ax)
    have eq : univ = A \ {x} ∪ insert x (univ \ A) := by
      ext z
      simp only [mem_univ,mem_sdiff,mem_singleton,mem_union,mem_insert]
      tauto
    rw [eq]
    refine .even (.join ?_ rest extra)
    refine disjoint_left.mpr fun z hz he => ?_
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp he with e|e
    · exact n (mem_singleton.mpr e)
    exact (mem_sdiff.mp e).2 m
  have paired : ∃ m, MatchingOn G A m := by
    cases h.outcome with
    | matched _ p => exact p
    | sources | odd | even | large => omega
  obtain ⟨_,m⟩ := paired
  have all := part.add (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
    (SemiTransitive.EvenCover.matching D m)
  rw [union_comm,union_sdiff_of_subset (subset_univ _)] at all
  exact all

theorem Terminal.even_word (h : Terminal D X) (part : Portions D (univ \ (X ∪ neighbors G X)))
    (even : Fintype.card V = 2*k) (large : 2 ≤ k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  by_cases small : X.card ≤ (neighbors G X).card + 1
  · exact (h.cover small part even).full large even.le
  by_cases pos : (neighbors G X).Nonempty
  · obtain ⟨ps,cuts⟩ := cuts_of_portions part
    apply cuts.word (h.stop.resolve_left small) h.toStage.disjoint pos large
    have card := card_le_univ (X ∪ neighbors G X)
    rw [card_union_of_disjoint h.toStage.disjoint] at card
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint h.toStage.disjoint]
    omega
  exact no_neighbors (not_nonempty_iff_eq_empty.mp pos) part large even.le

end
end KitaevTours.Surplus
