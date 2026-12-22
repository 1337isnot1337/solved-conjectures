import Conjectures.KitaevFrontier

/-! Follow the removal derivation forward. Only drops of two or four
enter the stack of groups to be restored in reverse order. -/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y W A B Z : Finset V}

theorem Frontier.matching (f : Frontier D X Y W H) (s : Stage G Y) (sub : A ⊆ Y)
    (size : A.card = B.card) (pairs : ∃ m, MatchingOn G (A ∪ B) m) :
    Remainder H D.costs (A ∪ B) := by
  obtain ⟨m,h⟩ := pairs
  have card := card_union_le A B
  exact .matched ⟨m,matching_mono f.cross (balanced_matching h s.independent sub
    subset_union_left (by omega))⟩

theorem Frontier.advance (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (part : Trim G A B ∨ Drop D A B) :
    ∃ W' H', Frontier D X (Y \ A) W' H' := by
  rcases part with trim|d
  · exact ⟨_,_,f.keep s rem (f.matching s rem.letters trim.size trim.paired)⟩
  by_cases three : A.card = B.card + 3
  · have cover : Covered (crossing G A) D.costs (A ∪ B) := by
      cases d with
      | two size => omega
      | three _ c => exact c
      | four empty letters _ =>
        obtain ⟨a,b,c,e,o,eq⟩ := letters
        rw [empty,eq,List.toFinset_card_of_nodup o.unique] at three
        simp at three
    have sub := (crossing_mono rem.letters).trans f.cross
    exact ⟨_,_,f.keep s rem (.of_covered (cover.mono sub))⟩
  have bounds := d.bounds
  exact ⟨_,_,f.defer s rem d (by omega)⟩

theorem Run.follow (run : Run D Y Z) (f : Frontier D X Y W H) :
    ∃ W' H', Frontier D X Z W' H' := by
  induction run generalizing W H with
  | done => exact ⟨_,_,f⟩
  | step s rem piece _ ih =>
    obtain ⟨_,_,next⟩ := f.advance s rem piece
    exact ih next

theorem Run.frontier (run : Run D X Z) (opt : Optimum G X) :
    ∃ W H, Frontier D X Z W H := run.follow (opt.start D)

theorem Pending.odd (pending : Pending D X W H) (odd : Fintype.card V % 2 = 1)
    (rest : Remainder H D.costs (univ \ W)) : Covered H D.costs (univ \ W) := by
  apply rest.odd
  have even := pending.even.even
  have le := card_le_univ W
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem Frontier.complete (f : Frontier D X Y W H)
    (part : Remainder H D.costs (span G Y)) : Remainder H D.costs (univ \ W) := by
  have sub : span G Y ⊆ univ \ W := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ x,disjoint_right.mp f.sep hx⟩
  have done := part.join (disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h) f.rest
  rwa [union_sdiff_of_subset sub] at done

theorem Frontier.last_two (f : Frontier D X Y W H) (s : Stage G Y)
    (size : Y.card = (neighbors G Y).card + 2) (d : Drop D Y (neighbors G Y)) :
    ∃ W' H', Pending D X W' H' ∧ Remainder H' D.costs (univ \ W') := by
  have p := f.earlier.step f.sep (f.zone s) f.subset Subset.rfl d (Or.inl size)
  refine ⟨_,_,p,?_⟩
  rw [show univ \ (W ∪ (Y ∪ neighbors G Y)) = (univ \ W) \ span G Y by
    ext x
    simp only [mem_sdiff,mem_union,span]
    tauto]
  exact f.tighten

end
end KitaevTours.Surplus
