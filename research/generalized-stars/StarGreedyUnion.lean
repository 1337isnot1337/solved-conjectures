import StarGreedyDefs

/-!
# Transferring selected rows to a union-closed family

We separate the union argument of StarExtraAdapter from the row selection.
Each representative contains its own index and otherwise only points of I.
Thus the selected indices determine the union outside I. A further row
avoiding the uncovered part of I adds exactly its own index.
-/

namespace Stars.Extras
open Finset

/-- Count a union of representatives and lift all eligible extra rows to
one-point extensions of this same union. -/
theorem covered_union {r : ℕ} {I P : Finset (Fin r)} {F : Fin r → Finset (Fin r)}
    {Good : Finset (Fin r) → Prop} (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (cover : ∀ x ∈ Iᶜ, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x))
    (out : P ⊆ Iᶜ) :
    let U := P.biUnion F
    Good U ∧ U.card + (I \ U).card = P.card + I.card ∧
      ∀ Y ⊆ Iᶜ \ P, (∀ y ∈ Y, Disjoint (I \ U) (F y)) →
        Y ⊆ Uᶜ ∧ Disjoint I Y ∧ ∀ y ∈ Y, Good (insert y U) := by
  intro U
  have good : Good U := by
    change Good (P.biUnion F)
    induction P using Finset.induction_on with
    | empty => simpa using empty
    | @insert x P _ ih =>
      obtain ⟨hx, hp⟩ := insert_subset_iff.mp out
      rw [biUnion_insert]
      exact join (cover x hx).2.2 (ih hp)
  have low : P ⊆ U := fun x hx => mem_biUnion.mpr ⟨x, hx, (cover x (out hx)).1⟩
  have high : U ⊆ P ∪ I := biUnion_subset.mpr fun x hx =>
    (cover x (out hx)).2.1.trans (insert_subset_iff.mpr ⟨mem_union_left _ hx, subset_union_right⟩)
  have full : U ∪ I = P ∪ I := Subset.antisymm (union_subset high subset_union_right)
    (union_subset (low.trans subset_union_left) subset_union_right)
  have sep : Disjoint P I := disjoint_left.mpr fun _ hp => mem_compl.mp (out hp)
  refine ⟨good, ?_, ?_⟩
  · have apart : Disjoint U (I \ U) :=
      disjoint_left.mpr fun _ hu hi => (mem_sdiff.mp hi).2 hu
    rw [← card_union_of_disjoint apart, union_sdiff_self_eq_union, full, card_union_of_disjoint sep]
  intro Y inside disj
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨yi, fresh⟩ := mem_sdiff.mp (inside hy)
    exact mem_compl.mpr fun h => mem_compl.mp yi ((mem_union.mp (high h)).resolve_left fresh)
  · exact disjoint_left.mpr fun _ hi hy => mem_compl.mp (mem_sdiff.mp (inside hy)).1 hi
  intro y hy
  obtain ⟨self, bound, member⟩ := cover y (mem_sdiff.mp (inside hy)).1
  have lift : F y ∪ U = insert y U := by
    refine Subset.antisymm (union_subset ?_ (subset_insert _ _))
      (insert_subset_iff.mpr ⟨mem_union_left _ self, subset_union_right⟩)
    intro x hx
    rcases mem_insert.mp (bound hx) with eq | xi
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    by_contra xu
    exact disjoint_left.mp (disj y hy) (mem_sdiff.mpr ⟨xi, xu⟩) hx
  rw [← lift]
  exact join member good

end Stars.Extras
