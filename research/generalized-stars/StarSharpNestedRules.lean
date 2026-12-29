import StarSharpDefs

/-!
# Restricting a failure of nested selection

Adding the fixed row back to both selections preserves inclusion.
In a column restriction the deleted column also returns to both
intersections, so the two shifts remain unchanged.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X P : Finset ι} {C : ι → Finset V}

/-- Adjoining all extra rows increases the index count by q and
leaves the intersection unchanged. -/
theorem nested_of_extra {q d : ℕ} (ok : ExtraRows I X C q d) : NestedRows I X C q d := by
  obtain ⟨P, sub, ne, size, E, inside, number, disj⟩ := ok
  have sep : Disjoint P E := disjoint_left.mpr fun _ hp he => (mem_sdiff.mp (inside he)).2 hp
  have same : I \ (P ∪ E).biUnion C = I \ P.biUnion C := by
    rw [union_biUnion]
    ext x
    constructor
    · intro h
      obtain ⟨xi, miss⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨xi, fun hp => miss (mem_union_left _ hp)⟩
    intro h
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, fun hit => ?_⟩
    obtain ⟨e, he, xe⟩ := mem_biUnion.mp ((mem_union.mp hit).resolve_left (mem_sdiff.mp h).2)
    exact disjoint_left.mp (disj e he) h xe
  refine ⟨P, sub, ne, size, P ∪ E, union_subset sub (inside.trans sdiff_subset),
    subset_union_left, ?_⟩
  rw [same, card_union_of_disjoint sep, number, ← Nat.add_assoc, size]

/-- Adding back only the fixed row raises the shift by one. -/
private theorem row_restore {i : ι} {d : ℕ} (hi : i ∈ X) (sub : P ⊆ X.erase i)
    (count : ((I \ C i) \ P.biUnion C).card + d = P.card) :
    insert i P ⊆ X ∧ (I \ (insert i P).biUnion C).card + (d+1) = (insert i P).card := by
  have fresh : i ∉ P := fun h => notMem_erase _ _ (sub h)
  have same : I \ (insert i P).biUnion C = (I \ C i) \ P.biUnion C := by
    rw [biUnion_insert]
    ext x
    simp [not_or, and_assoc]
  refine ⟨insert_subset_iff.mpr ⟨hi, sub.trans (erase_subset _ _)⟩, ?_⟩
  rw [same, card_insert_of_notMem fresh, ← Nat.add_assoc, count]

/-- Restore a fixed row and one column common to all the rows of
the selection. The index count and intersection size both rise by one. -/
theorem column_restore {i : ι} {x : V} {d : ℕ} (hi : i ∈ X) (hx : x ∈ I \ C i)
    (sub : P ⊆ (X.filter fun t => x ∉ C t).erase i)
    (count : (((I \ C i).erase x) \ P.biUnion C).card + d = P.card) :
    insert i P ⊆ X ∧ (I \ (insert i P).biUnion C).card + d = (insert i P).card := by
  have fresh : i ∉ P := fun h => notMem_erase _ _ (sub h)
  have keep : x ∉ P.biUnion C := by
    intro hit
    obtain ⟨k, hk, xk⟩ := mem_biUnion.mp hit
    exact (mem_filter.mp (mem_of_mem_erase (sub hk))).2 xk
  have lift : I \ (insert i P).biUnion C = insert x (((I \ C i).erase x) \ P.biUnion C) := by
    rw [biUnion_insert]
    ext y
    by_cases eq : y = x
    · subst y
      simp [(mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, keep]
    simp [eq, not_or, and_assoc]
  refine ⟨insert_subset_iff.mpr ⟨hi, sub.trans ((erase_subset _ _).trans (filter_subset _ _))⟩, ?_⟩
  rw [lift, card_insert_of_notMem (fun h => notMem_erase _ _ (mem_sdiff.mp h).1),
    card_insert_of_notMem fresh]
  omega

/-- A nested failure rules out extra rows and persists under either restriction. -/
theorem nested_rules (C : ι → Finset V) (q : ℕ) :
    Rules C q (fun I X j => ¬ NestedRows I X C q (j+1)) := by
  constructor
  · exact fun bad ok => bad (nested_of_extra ok)
  · rintro I X j i bad hi ⟨P, ps, _, pc, Q, qs, pq, qc⟩
    obtain ⟨ps', pc'⟩ := row_restore hi ps pc
    obtain ⟨qs', qc'⟩ := row_restore hi qs qc
    exact bad ⟨insert i P, ps', insert_nonempty _ _, pc', insert i Q, qs',
      insert_subset_insert i pq, by omega⟩
  rintro I X j i x bad hi hx ⟨P, ps, _, pc, Q, qs, pq, qc⟩
  obtain ⟨ps', pc'⟩ := column_restore hi hx ps pc
  obtain ⟨qs', qc'⟩ := column_restore hi hx qs qc
  exact bad ⟨insert i P, ps', insert_nonempty _ _, pc', insert i Q, qs',
    insert_subset_insert i pq, qc'⟩

end Stars.Extras.Sharp
