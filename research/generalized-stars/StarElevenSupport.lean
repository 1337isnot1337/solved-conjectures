import StarElevenDefs

/-!
# Triangles confined by a small number of spare edges

A triangle meeting the exterior of a set needs at least two edges there.
With at most two spare edges, there is at most one such triangle, and
it contributes exactly one new vertex.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {F G : Finset (Finset A)} {W T : Finset A}

/-- A triangle leaving W uses two or three edges outside W. -/
private theorem exterior (three : T.card = 3) (out : ¬ T ⊆ W) (cover : powersetCard 2 T ⊆ G)
    (cap : (G \ powersetCard 2 W).card ≤ 2) :
    (T ∩ W).card = 2 ∧ (G \ powersetCard 2 W).card = 2 ∧
      G \ powersetCard 2 W ⊆ powersetCard 2 T := by
  have sub : powersetCard 2 T \ powersetCard 2 W ⊆ G \ powersetCard 2 W := by
    intro P hp
    exact mem_sdiff.mpr ⟨cover (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have le := card_le_card sub
  have sum := card_sdiff_add_card_inter (powersetCard 2 T) (powersetCard 2 W)
  rw [← powersetCard_inter, card_powersetCard, card_powersetCard, three,
    show Nat.choose 3 2 = 3 by decide] at sum
  have lt : (T ∩ W).card < T.card :=
    card_lt_card ⟨inter_subset_left, fun h => out (h.trans inter_subset_right)⟩
  have two : (T ∩ W).card = 2 := by
    by_contra! h
    have one : (T ∩ W).card.choose 2 ≤ 0 :=
      Nat.choose_le_choose 2 (show (T ∩ W).card ≤ 1 by omega)
    omega
  rw [two, Nat.choose_self] at sum
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨two, by omega, eq ▸ sdiff_subset⟩

/-- Two spare edges allow at most one additional triangle and at most
one additional point. One spare edge cannot enlarge the support. -/
theorem spare_edges (u : Uniform F 3) (cover : F.biUnion (powersetCard 2) ⊆ G)
    (cap : (G \ powersetCard 2 W).card ≤ 2) :
    (F.biUnion id).card ≤ W.card + 1 ∧ F.card ≤ (F.filter (· ⊆ W)).card + 1 ∧
      ((G \ powersetCard 2 W).card ≤ 1 → (F.biUnion id).card ≤ W.card) := by
  by_cases all : ∀ T ∈ F, T ⊆ W
  · have sub : F.biUnion id ⊆ W := biUnion_subset_iff_forall_subset.mpr all
    have eq : F.filter (· ⊆ W) = F := filter_true_of_mem all
    exact ⟨(card_le_card sub).trans (Nat.le_succ _), by rw [eq]; omega, fun _ => card_le_card sub⟩
  push Not at all
  obtain ⟨T, ht, out⟩ := all
  have three := u T ht
  obtain ⟨two, count, sub⟩ := exterior three out
    ((subset_biUnion_of_mem (powersetCard 2) ht).trans cover) cap
  -- Any second exterior triangle would share both spare edges with T.
  have unique (P : Finset A) (hp : P ∈ F) (leaves : ¬ P ⊆ W) : P = T := by
    have size := u P hp
    obtain ⟨_, _, edges⟩ := exterior size leaves
      ((subset_biUnion_of_mem (powersetCard 2) hp).trans cover) cap
    have bound := card_le_card (subset_inter edges sub)
    rw [← powersetCard_inter, card_powersetCard, count] at bound
    have enough : 3 ≤ (P ∩ T).card := by
      by_contra! small
      have : (P ∩ T).card.choose 2 ≤ 1 :=
        Nat.choose_le_choose 2 (show (P ∩ T).card ≤ 2 by omega)
      omega
    have left : P ∩ T = P := eq_of_subset_of_card_le inter_subset_left (by omega)
    have right : P ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact left.symm.trans right
  have points : F.biUnion id ⊆ T ∪ W := by
    rw [biUnion_subset_iff_forall_subset]
    intro P hp
    by_cases h : P ⊆ W
    · exact h.trans subset_union_right
    rw [unique P hp h]
    exact subset_union_left
  have triangles : F ⊆ insert T (F.filter (· ⊆ W)) := by
    intro P hp
    by_cases h : P ⊆ W
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hp, h⟩)
    exact mem_insert.mpr (.inl (unique P hp h))
  have sum := card_union_add_card_inter T W
  exact ⟨(card_le_card points).trans (by omega),
    (card_le_card triangles).trans (card_insert_le _ _), by omega⟩

end Stars.Eleven
