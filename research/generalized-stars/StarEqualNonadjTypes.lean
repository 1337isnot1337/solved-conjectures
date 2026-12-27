import StarEqualLight

/-!
# Four high points and at most two triples meeting them once

A member meeting the high points once would need three such triples.
A member meeting them twice needs two such triples, which determine
the member. Counting the 28 high incidences then rules out even this
single possible member and leaves exactly seven members on low points.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V B F : Finset A}

private theorem no_one (s : Setup E H V) (few : (H.filter fun T => (T ∩ B).card = 1).card ≤ 2)
    (hf : F ∈ E) : (F ∩ B).card ≠ 1 := by
  intro one
  have sub : (powersetCard 3 F).filter (F ∩ B ⊆ ·) ⊆
      H.filter (fun T => (T ∩ B).card = 1) := by
    intro T ht
    obtain ⟨tf, hit⟩ := mem_filter.mp ht
    have same : T ∩ B = F ∩ B := Subset.antisymm
      (inter_subset_inter_right (mem_powersetCard.mp tf).1) (subset_inter hit inter_subset_right)
    rw [s.shadow]
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨F, hf, tf⟩, by rw [same, one]⟩
  have le := (card_le_card sub).trans few
  rw [card_filter_powersetCard_subset _ _ _ inter_subset_left (by omega), s.uniform F hf, one] at le
  exact (by decide : ¬ Nat.choose (4 - 1) (3 - 1) ≤ 2) le

private theorem two_recover (s : Setup E H V)
    (few : (H.filter fun T => (T ∩ B).card = 1).card ≤ 2)
    (hf : F ∈ E) (two : (F ∩ B).card = 2) :
    (H.filter fun T => (T ∩ B).card = 1).card = 2 ∧
    H.filter (fun T => (T ∩ B).card = 1) ⊆ powersetCard 3 F := by
  have size : (F \ B).card = 2 := by
    have := card_sdiff_add_card_inter F B
    rw [s.uniform F hf] at this
    omega
  have count : ((powersetCard 3 F).filter (F \ B ⊆ ·)).card = 2 := by
    rw [card_filter_powersetCard_subset _ _ _ sdiff_subset (by omega), s.uniform F hf, size]
    decide
  have eq : (powersetCard 3 F).filter (F \ B ⊆ ·) =
      H.filter (fun T => (T ∩ B).card = 1) := by
    refine eq_of_subset_of_card_le ?_ (few.trans_eq count.symm)
    intro T ht
    obtain ⟨tf, low⟩ := mem_filter.mp ht
    obtain ⟨inc, three⟩ := mem_powersetCard.mp tf
    have same : T \ B = F \ B := by
      refine Subset.antisymm ?_ ?_
      · intro x hx
        exact mem_sdiff.mpr ⟨inc (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      intro x hx
      exact mem_sdiff.mpr ⟨low hx, (mem_sdiff.mp hx).2⟩
    have := card_sdiff_add_card_inter T B
    rw [same, size] at this
    rw [s.shadow]
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨F, hf, tf⟩, by omega⟩
  rw [← eq]
  exact ⟨count, filter_subset ..⟩

private theorem few_two (s : Setup E H V) (few : (H.filter fun T => (T ∩ B).card = 1).card ≤ 2) :
    (E.filter fun F => (F ∩ B).card = 2).card ≤ 1 := by
  apply card_le_one.mpr
  intro F hf G hg
  obtain ⟨f, ft⟩ := mem_filter.mp hf
  obtain ⟨g, gt⟩ := mem_filter.mp hg
  obtain ⟨size, left⟩ := two_recover s few f ft
  have right := (two_recover s few g gt).2
  by_contra ne
  have bound := card_le_card (subset_inter left right)
  rw [size, ← powersetCard_inter, card_powersetCard] at bound
  have : (F ∩ G).card.choose 3 ≤ 1 :=
    Nat.choose_le_choose 3 (pair_small (s.uniform F f) (s.uniform G g) ne)
  omega

theorem incidence_count (E : Finset (Finset A)) (B : Finset A) :
    (∑ v ∈ B, linkDegree E {v}) = ∑ F ∈ E, (F ∩ B).card := by
  simp only [linkDegree, card_filter, singleton_subset_iff]
  rw [sum_comm]
  simp only [← card_filter, filter_mem_eq_inter, inter_comm B]

/-- Counting the high incidences leaves seven all-low members.
Every other member contains at least three high points. -/
theorem high_types (s : Setup E H V) (count : E.card = 16)
    (four : B.card = 4) (large : ∀ x ∈ B, linkDegree E {x} = 7)
    (few : (H.filter fun T => (T ∩ B).card = 1).card ≤ 2) :
    (E.filter (Disjoint · B)).card = 7 ∧
    ∀ F ∈ E, ¬ Disjoint F B → 3 ≤ (F ∩ B).card := by
  have atMost : (E.filter fun F => (F ∩ B).card = 4).card ≤ 1 := by
    have same (F) (hf : F ∈ E.filter fun F => (F ∩ B).card = 4) : F = B := by
      obtain ⟨mem, size⟩ := mem_filter.mp hf
      have a : F ∩ B = F := eq_of_subset_of_card_le inter_subset_left (by rw [size, s.uniform F mem])
      have b : F ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [size, four])
      exact a.symm.trans b
    exact card_le_one.mpr fun F f G g => (same F f).trans (same G g).symm
  have tally : (∑ F ∈ E, (F ∩ B).card) + (E.filter fun F => (F ∩ B).card = 2).card +
      3 * (E.filter (Disjoint · B)).card =
      (∑ _F ∈ E, (3 : ℕ)) + (E.filter fun F => (F ∩ B).card = 4).card := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F hf => ?_
    have := no_one s few hf
    have le := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
    simp only [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    split_ifs <;> omega
  have total := sum_congr (s₁ := B) rfl large
  rw [incidence_count, sum_const, smul_eq_mul, four] at total
  rw [sum_const, smul_eq_mul, count] at tally
  have := few_two s few
  refine ⟨by omega, fun F hf hit => ?_⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hit))
  have := no_one s few hf
  by_contra! lt
  have pos2 : 0 < (E.filter fun T => (T ∩ B).card = 2).card :=
    card_pos.mpr ⟨F, mem_filter.mpr ⟨hf, by omega⟩⟩
  omega

end Stars.Eleven.Light
