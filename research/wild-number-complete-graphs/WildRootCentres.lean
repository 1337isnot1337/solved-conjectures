import WildRootCentrePair

/-!
# Distinct groups with at least two centres meet in at most one point

Given a common pair, each centre lies on that pair or among its
at most three neighbours. A centre on the pair determines the group.
Otherwise the two sets of centres have a point in common.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G G' : Finset V} {p q : V}

private theorem centres_in (hg : G ∈ (pool z).powersetCard 5)
    (hp : p ∈ G) (hq : q ∈ G.erase p) :
    centres F z G ⊆ {p,q} ∪ nb F z p q := by
  intro x hx
  by_cases eq : x ∈ ({p,q} : Finset V)
  · exact mem_union_left _ eq
  simp only [mem_insert, mem_singleton, not_or] at eq
  have xg := (mem_filter.mp hx).1
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨eq.1, (mem_powersetCard.mp hg).1 xg⟩, eq.2,
    ((mem_centre_iff F z hg).mp hx).2 _ (mem_powersetCard.mpr ⟨?_, ?_⟩) (by simp)⟩
  · exact insert_subset hp (insert_subset (mem_of_mem_erase hq) (singleton_subset_iff.mpr xg))
  rw [card_insert_of_notMem (by simp [(mem_erase.mp hq).1.symm, Ne.symm eq.1]),
    card_pair (Ne.symm eq.2)]

private theorem centre_on_pair (hg : G ∈ (pool z).powersetCard 5)
    (hp : p ∈ centres F z G) (hq : q ∈ G.erase p)
    (hg' : G' ∈ (pool z).powersetCard 5) (lg' : 2 ≤ (centres F z G').card)
    (hp' : p ∈ G') (hq' : q ∈ G'.erase p) : G = G' := by
  obtain ⟨r, hr, ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset V).card < (centres F z G').card by rw [card_singleton]; omega)
  have rg : r ∈ G := by
    rw [centre_cover F z hg hp hq]
    exact centres_in F z hg' hp' hq' hr
  have ne' : r ≠ p := fun e => ne (mem_singleton.mpr e)
  exact centre_pair_cross F z hg hp (mem_erase.mpr ⟨ne', rg⟩) hg' hr
    (mem_erase.mpr ⟨ne'.symm, hp'⟩)

/-- Two centres in each group force a common centre if there are
two common points and none of them is a centre. -/
theorem large_pair (hg : G ∈ (pool z).powersetCard 5) (lg : 2 ≤ (centres F z G).card)
    (hg' : G' ∈ (pool z).powersetCard 5) (lg' : 2 ≤ (centres F z G').card)
    (two : 2 ≤ (G ∩ G').card) : G = G' := by
  classical
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp two
  obtain ⟨pg, pg'⟩ := mem_inter.mp hp
  obtain ⟨qg, qg'⟩ := mem_inter.mp hq
  have pq := mem_erase.mpr ⟨ne.symm, qg⟩
  have pq' := mem_erase.mpr ⟨ne.symm, qg'⟩
  have qp := mem_erase.mpr ⟨ne, pg⟩
  have qp' := mem_erase.mpr ⟨ne, pg'⟩
  by_cases pc : p ∈ centres F z G
  · exact centre_on_pair F z hg pc pq hg' lg' pg' pq'
  by_cases qc : q ∈ centres F z G
  · exact centre_on_pair F z hg qc qp hg' lg' qg' qp'
  by_cases pc' : p ∈ centres F z G'
  · exact (centre_on_pair F z hg' pc' pq' hg lg pg pq).symm
  by_cases qc' : q ∈ centres F z G'
  · exact (centre_on_pair F z hg' qc' qp' hg lg qg qp).symm
  have sub : centres F z G ∪ centres F z G' ⊆ nb F z p q := by
    intro x hx
    have u := union_subset (centres_in F z hg pg pq) (centres_in F z hg' pg' pq') hx
    refine (mem_union.mp u).resolve_left ?_
    simp only [mem_union] at hx
    simp only [mem_insert, mem_singleton]
    grind
  have lim := (card_le_card sub).trans (nb_le F z ((mem_powersetCard.mp hg).1 pg)
    (erase_subset_erase _ (mem_powersetCard.mp hg).1 pq))
  have := card_union_add_card_inter (centres F z G) (centres F z G')
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (centres F z G ∩ centres F z G').card by omega)
  obtain ⟨rc, rc'⟩ := mem_inter.mp hr
  have pr : p ≠ r := fun e => pc (e.symm ▸ rc)
  exact centre_pair F z hg rc (mem_erase.mpr ⟨pr, pg⟩) hg' rc' (mem_erase.mpr ⟨pr, pg'⟩)

end WildFour.Factorization.Rooted
