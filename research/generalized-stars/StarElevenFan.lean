import StarElevenDefs

/-!
# A vertex on at least five graph triangles

Let D be the union of their opposite edges and W the result of adjoining
their common vertex y. The graph has at least five edges within D and
one further edge from each point of D to y.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {F G : Finset (Finset A)} {y : A}

/-- Count graph edges in W and graph edges avoiding y. -/
theorem fan_bound (small : G.card ≤ 11) (many : 5 ≤ linkDegree (cliques G 1 3) {y}) :
    ∃ W : Finset A, 5 ≤ W.card ∧ (G \ powersetCard 2 W).card + W.card ≤ 7 ∧
      (G.filter (y ∉ ·)).card + W.card ≤ 12 ∧
      W.card ≤ ((G.filter (y ∉ ·)).biUnion id).card + 1 := by
  let K := linkFamily (cliques G 1 3) {y}
  let D := K.biUnion id
  let W := insert y D
  have u : Uniform K 2 := KK.link_uniform (cliques_uniform G 1 3) y
  have high : 5 ≤ K.card := many.trans_eq (linkFamily_card _ _).symm
  have data (P : Finset A) (hp : P ∈ K) : y ∉ P ∧ powersetCard 2 (insert y P) ⊆ G := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨mem, hit⟩ := mem_filter.mp ht
    rw [sdiff_singleton_eq_erase, insert_erase (singleton_subset_iff.mp hit)]
    exact ⟨notMem_erase _ _, (mem_filter.mp mem).2⟩
  have use : K ⊆ G.filter (y ∉ ·) := fun P hp => mem_filter.mpr
    ⟨(data P hp).2 (mem_powersetCard.mpr ⟨subset_insert _ _, u P hp⟩), (data P hp).1⟩
  have out : y ∉ D := by
    intro h
    obtain ⟨P, hp, yp⟩ := mem_biUnion.mp h
    exact (data P hp).1 yp
  have size : W.card = D.card + 1 := card_insert_of_notMem out
  have low : 4 ≤ D.card := by
    by_contra! h
    have sub : K ⊆ powersetCard 2 D := fun P hp => mem_powersetCard.mpr
      ⟨subset_biUnion_of_mem id hp, u P hp⟩
    have bound := high.trans (card_le_card sub)
    rw [card_powersetCard] at bound
    have : D.card.choose 2 ≤ 3 := Nat.choose_le_choose 2 (show D.card ≤ 3 by omega)
    omega
  let I := G ∩ powersetCard 2 W
  have inD : D ⊆ (G.filter (y ∉ ·)).biUnion id := by
    intro z hz
    obtain ⟨P, hp, zp⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨P, use hp, zp⟩
  have inI : K ⊆ I.filter (y ∉ ·) := by
    intro P hp
    have sub : P ⊆ D := subset_biUnion_of_mem id hp
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp (use hp)).1,
      mem_powersetCard.mpr ⟨sub.trans (subset_insert ..), u P hp⟩⟩, (data P hp).1⟩
  have spokes : D.card ≤ (I.filter (y ∈ ·)).card := by
    refine card_le_card_of_injOn (fun z => ({y, z} : Finset A)) ?_ ?_
    · intro z hz
      obtain ⟨P, hp, zp⟩ := mem_biUnion.mp hz
      have pair := card_pair (show y ≠ z from fun h => out (h.symm ▸ hz))
      exact mem_filter.mpr ⟨mem_inter.mpr
        ⟨(data P hp).2 (mem_powersetCard.mpr
          ⟨insert_subset_insert _ (singleton_subset_iff.mpr zp), pair⟩),
        mem_powersetCard.mpr ⟨insert_subset_insert _ (singleton_subset_iff.mpr hz), pair⟩⟩,
        mem_insert_self ..⟩
    intro a ha b _ eq
    change ({y, a} : Finset A) = {y, b} at eq
    have ab : a ∈ ({y, b} : Finset A) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp ab).resolve_left (fun h => out (h ▸ ha)))
  have step : (I.filter (y ∈ ·)) ⊆ G.filter (y ∈ ·) := fun P hp => mem_filter.mpr
    ⟨(mem_inter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have split := card_filter_add_card_filter_not (s := I) (y ∈ ·)
  have all := card_filter_add_card_filter_not (s := G) (y ∈ ·)
  have count := card_sdiff_add_card_inter G (powersetCard 2 W)
  change (G \ powersetCard 2 W).card + I.card = _ at count
  have := card_le_card inI
  have := card_le_card step
  have := card_le_card inD
  exact ⟨W, by omega, by omega, by omega, by omega⟩

end Stars.Eleven
