import StarEqualSevenData
import StarElevenBound

/-!
# Attainment and separation of the seven four-set families

Each family gives sixteen cliques in its own triple shadow. The
degree-eleven upper bound leaves no room for another clique.
Counting squared intersections distinguishes the four-set families.
-/

namespace Stars.Eleven.Examples
open Finset

/-- The triple shadow realizes the specified family at the optimum. -/
theorem seven_extremal (i : Fin 7) :
    Uniform (sevenHost i) 3 ∧
      (∀ P : Finset (Fin 10), P.card = 1 → linkDegree (sevenHost i) P ≤ 11) ∧
      cliques (sevenHost i) 2 4 = seven i ∧ (seven i).card = 16 := by
  obtain ⟨count, size, cap, _⟩ := seven_data i
  have degree (P : Finset (Fin 10)) (one : P.card = 1) : linkDegree (sevenHost i) P ≤ 11 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp one
    exact cap x
  refine ⟨?_, degree, Eq.symm (eq_of_subset_of_card_le ?_ ?_), count⟩
  · intro T ht
    obtain ⟨F, _, h⟩ := mem_biUnion.mp ht
    exact (mem_powersetCard.mp h).2
  · intro T ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size T ht⟩,
      subset_biUnion_of_mem (powersetCard 3) ht⟩
  rw [count]
  exact (triple_cap_eleven_bound degree).trans_eq
    (by rw [Fintype.card_fin]; decide)

/-- No two families in the list are related by a permutation. -/
theorem seven_nonisomorphic {i j : Fin 7} (ne : i ≠ j) (p : Equiv.Perm (Fin 10)) :
    (seven i).map (mapEmbedding p.toEmbedding).toEmbedding ≠ seven j := by
  intro iso
  apply ne
  apply seven_distinct
  rw [← (seven_data i).2.2.2, ← (seven_data j).2.2.2, ← iso]
  unfold moment
  rw [sum_map]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_map]
  refine sum_congr rfl fun T _ => ?_
  change _ = (F.map p.toEmbedding ∩ T.map p.toEmbedding).card ^ 2
  rw [← map_inter, card_map]

end Stars.Eleven.Examples
