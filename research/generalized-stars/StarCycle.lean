import StarCliques

/-! # Equality at the endpoint where cliques are edges -/

namespace Stars
open Finset

/-- The four-cycle with its vertices in cyclic order. -/
def cycle4 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

/-- Every block in a 2-shadow of triples supplies a triangle.
The four-cycle cannot be such a shadow, even allowing blocks to overlap. -/
theorem cycle4_no_shadow :
    ¬ ∃ B, Uniform B 3 ∧ cycle4 = B.biUnion (powersetCard 2) := by
  rintro ⟨B, u, eq⟩
  have edge : {0, 1} ∈ cycle4 := by decide +kernel
  rw [eq] at edge
  obtain ⟨X, hx, _⟩ := mem_biUnion.mp edge
  have triangle : X ∈ cliques cycle4 1 3 := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, u X hx⟩, ?_⟩
    rw [eq]
    exact subset_biUnion_of_mem (powersetCard 2) hx
  have none : cliques cycle4 1 3 = ∅ := by decide +kernel
  rw [none] at triangle
  exact notMem_empty X triangle

/-- At i = 1, t = 2 and r = i+1, both clique counts attain equality.
Neither a packing nor a Steiner system of triples gives this graph. -/
theorem cycle4_endpoint :
    Uniform cycle4 2 ∧
    (∀ P : Finset (Fin 4), P.card = 1 → linkDegree cycle4 P ≤ 2) ∧
    (cliques cycle4 1 2).card * Nat.choose 2 1 =
      (Fintype.card (Fin 4)).choose 1 * Nat.choose 2 (2-1) ∧
    (cliques cycle4 1 2).card * Nat.choose 3 2 = cycle4.card * Nat.choose 3 2 ∧
    (¬ ∃ B : Finset (Finset (Fin 4)), Uniform B 3 ∧
      (↑B : Set (Finset (Fin 4))).PairwiseDisjoint (powersetCard 1) ∧
      cycle4 = B.biUnion (powersetCard 2)) ∧
    (¬ ∃ B, IsSteiner B 1 3 ∧ cycle4 = B.biUnion (powersetCard 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Uniform
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro ⟨B, u, _, eq⟩
    exact cycle4_no_shadow ⟨B, u, eq⟩
  rintro ⟨B, design, eq⟩
  exact cycle4_no_shadow ⟨B, design.1, eq⟩

end Stars
