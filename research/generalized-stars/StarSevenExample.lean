import StarSeven

/-!
# An optimizer without the four-neighbour bound at maximum degree seven

Use two disjoint cores of size three and three further vertices.
Each further vertex completes one four-clique with each core.
-/

namespace Stars
open Finset

private def sixFours : Finset (Finset (Fin 9)) :=
  {{0,1,2,6}, {0,1,2,7}, {0,1,2,8}, {3,4,5,6}, {3,4,5,7}, {3,4,5,8}}

/-- At degree seven a nine-vertex optimizer can violate the support
condition forced by equality at degree six. -/
theorem triple_four_seven_example :
    ∃ H : Finset (Finset (Fin 9)), Uniform H 3 ∧
      (∀ P : Finset (Fin 9), P.card = 1 → linkDegree H P ≤ 7) ∧
      (cliques H 2 4).card = 6 ∧ ¬ ShortLinks (cliques H 2 4) 1 4 := by
  let H := sixFours.biUnion (powersetCard 3)
  have u : Uniform H 3 := by
    intro T ht
    obtain ⟨_, _, sub⟩ := mem_biUnion.mp ht
    exact (mem_powersetCard.mp sub).2
  have deg : ∀ x : Fin 9, linkDegree H {x} ≤ 7 := by
    unfold H linkDegree
    decide +kernel
  have degree (P : Finset (Fin 9)) (hp : P.card = 1) : linkDegree H P ≤ 7 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp hp
    exact deg x
  have sz : ∀ F ∈ sixFours, F.card = 4 := by decide +kernel
  have sub : sixFours ⊆ cliques H 2 4 := by
    intro F hf
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz _ hf⟩,
      subset_biUnion_of_mem (powersetCard 3) hf⟩
  have eq : sixFours = cliques H 2 4 := eq_of_subset_of_card_le sub
    ((triple_four_seven_bound degree).trans (by rw [Fintype.card_fin]; decide +kernel))
  refine ⟨H, u, degree, ?_⟩
  rw [← eq]
  refine ⟨by decide +kernel, fun short => ?_⟩
  have ht := short {6} (card_singleton _)
  exact (by decide +kernel :
    ¬ (((sixFours.filter fun F => ({6} : Finset (Fin 9)) ⊆ F).biUnion id) \ {6}).card ≤ 4) ht

end Stars
