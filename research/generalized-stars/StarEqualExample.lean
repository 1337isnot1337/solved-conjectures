import StarElevenBound
import StarEqualExampleData

/-!
# Six pairwise nonisomorphic examples attaining the degree-eleven bound

Every listed four-set is a clique by the definition of its host.
The all-orders upper bound shows that the lists are complete, so the
intersection moments of the lists distinguish the hosts themselves.
-/

namespace Stars.Eleven.Examples
open Finset

/-- Each host has thirty-six triples, maximum degree at most eleven and
exactly sixteen four-cliques, namely the prescribed family. -/
theorem extremal (i : Fin 6) :
    Uniform (host i) 3 ∧ (host i).card = 36 ∧
    (∀ P : Finset (Fin 10), P.card = 1 → linkDegree (host i) P ≤ 11) ∧
    cliques (host i) 2 4 = family i ∧ (cliques (host i) 2 4).card = 16 ∧
    moment (cliques (host i) 2 4) = value i := by
  obtain ⟨count, size, triples, cap, score⟩ := data i
  have u : Uniform (host i) 3 := by
    intro T ht
    obtain ⟨F, _, h⟩ := mem_biUnion.mp ht
    exact (mem_powersetCard.mp h).2
  have degree (P : Finset (Fin 10)) (one : P.card = 1) : linkDegree (host i) P ≤ 11 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp one
    exact cap x
  have lower : family i ⊆ cliques (host i) 2 4 := by
    intro F hf
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size F hf⟩,
      subset_biUnion_of_mem (powersetCard 3) hf⟩
  have upper := triple_cap_eleven_bound degree
  rw [Fintype.card_fin, show rounded 10 6 4 = 16 by decide] at upper
  have eq := eq_of_subset_of_card_le lower (upper.trans_eq count.symm)
  exact ⟨u, triples, degree, eq.symm, by rw [← eq, count], by rw [← eq, score]⟩

private theorem invariant (E : Finset (Finset (Fin 10))) (e : Fin 10 ↪ Fin 10) :
    moment (E.map (mapEmbedding e).toEmbedding) = moment E := by
  unfold moment
  rw [sum_map]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_map]
  refine sum_congr rfl fun T _ => ?_
  change ((F.map e ∩ T.map e).card) ^ 2 = _
  rw [← map_inter, card_map]

/-- No permutation of the ten vertices carries one displayed triple
system to a different one. -/
theorem nonisomorphic {i j : Fin 6} (ne : i ≠ j) (p : Equiv.Perm (Fin 10)) :
    (host i).map (mapEmbedding p.toEmbedding).toEmbedding ≠ host j := by
  intro iso
  obtain ⟨_, _, _, _, ci, si⟩ := extremal i
  obtain ⟨_, _, _, _, cj, sj⟩ := extremal j
  let e := p.toEmbedding
  have sub : (cliques (host i) 2 4).map (mapEmbedding e).toEmbedding ⊆
      cliques (host j) 2 4 := by
    intro F h
    obtain ⟨T, ht, rfl⟩ := mem_map.mp h
    change T.map e ∈ cliques (host j) 2 4
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_map]
      exact cliques_uniform _ _ _ _ ht
    rw [powersetCard_map, ← iso]
    exact map_subset_map.mpr (mem_filter.mp ht).2
  have eq := eq_of_subset_of_card_le sub (by rw [card_map, ci, cj])
  apply ne
  apply distinct
  rw [← si, ← sj, ← eq, invariant]

end Stars.Eleven.Examples
