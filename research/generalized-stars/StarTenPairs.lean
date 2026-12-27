import StarTenDefs

/-!
# Charging pairs of external triples to missing triples

At each of the six vertices the external degree is at most the number
of missing triples through that vertex. Every pair of distinct missing
triples has at most two common vertices.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] {H : Finset (Finset A)} {C : Finset A} {x : A}

/-- The ten triples in C through x use all available degree slots
except for those that are missing. -/
theorem outside_at (six : C.card = 6)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) (hx : x ∈ C) :
    (outside H C x).card ≤ ((missingInside H C 3).filter fun T => x ∈ T).card := by
  have dis : Disjoint (outside H C x) (through x C ∩ H) := by
    refine disjoint_left.mpr fun T ho hi => (mem_filter.mp ho).2.2 ?_
    exact (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hi).1).1).1
  have sub : outside H C x ∪ (through x C ∩ H) ⊆ H.filter ({x} ⊆ ·) := by
    intro T ht
    rcases mem_union.mp ht with ho | hi
    · obtain ⟨host, mark, _⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨host, singleton_subset_iff.mpr mark⟩
    obtain ⟨inside, host⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨host, (mem_filter.mp inside).2⟩
  have cap := (card_le_card sub).trans (degree {x} (card_singleton _))
  rw [card_union_of_disjoint dis] at cap
  have count := card_sdiff_add_card_inter (through x C) H
  have holes : through x C \ H = (missingInside H C 3).filter (fun T => x ∈ T) := by
    ext T
    simp only [through, missingInside, mem_sdiff, mem_filter, singleton_subset_iff]
    tauto
  rw [holes, through_count hx, six, show Nat.choose (6 - 1) 2 = 10 by decide] at count
  omega

private theorem common_pair (C : Finset A) (P : Finset (Finset A))
    (pair : P ∈ powersetCard 2 (missingInside H C 3)) :
    (C.filter fun x => ∀ T ∈ P, x ∈ T).card ≤ 2 := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp pair
  obtain ⟨T, S, ne, rfl⟩ := card_eq_two.mp size
  have three {U} (h : U ∈ ({T,S} : Finset (Finset A))) : U.card = 3 :=
    (mem_powersetCard.mp (mem_sdiff.mp (sub h)).1).2
  have t := three (U := T) (by simp)
  have s := three (U := S) (by simp)
  have bound : (T ∩ S).card ≤ 2 := by
    by_contra! large
    exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : T.card ≤ (T ∩ S).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  refine (card_le_card ?_).trans bound
  intro x hx
  have mem := (mem_filter.mp hx).2
  exact mem_inter.mpr ⟨mem T (by simp), mem S (by simp)⟩

/-- Count pairs first at their common vertex, then by their two distinct
missing triples. Only the common vertices can mark a given pair. -/
theorem outside_bound (six : C.card = 6)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) :
    (∑ x ∈ C, (outside H C x).card.choose 2) ≤ 2 * (missingInside H C 3).card.choose 2 := by
  let F := missingInside H C 3
  let pairs := powersetCard 2 F
  calc
    _ ≤ ∑ x ∈ C, (pairs.filter fun P => ∀ T ∈ P, x ∈ T).card := by
      refine sum_le_sum fun x hx => (Nat.choose_le_choose 2 (outside_at six degree hx)).trans ?_
      rw [← card_powersetCard]
      refine card_le_card fun P hp => ?_
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hp
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (filter_subset ..), card⟩,
        fun T ht => (mem_filter.mp (sub ht)).2⟩
    _ = ∑ P ∈ pairs, (C.filter fun x => ∀ T ∈ P, x ∈ T).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _P ∈ pairs, 2 := sum_le_sum fun P hp => common_pair C P hp
    _ = _ := by simp only [sum_const, smul_eq_mul, pairs, F, card_powersetCard, Nat.mul_comm]

/-- With at most four missing triples the loss is at most fifteen.
A crossing clique forces a strict inequality. -/
theorem count_bound {i t h : ℕ} (small : h ≤ 4) (inside : i + 3 * h ≤ 15 + h.choose 2)
    (cross : 3 * t ≤ 2 * h.choose 2) : i + t ≤ 15 ∧ (15 ≤ i + t → t = 0) := by
  have cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rw [Nat.choose_two_right] at inside cross
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

end Stars.Ten
