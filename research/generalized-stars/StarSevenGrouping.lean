import StarSevenDefs

/-!
# Counting groups of three four-cliques

Disjoint groups use three cliques each. Partition the vertices of
clique degree three by their group. Each class lies in three distinct
four-sets, so it has at most three points. Equality in the sum forces
every class to have exactly three points.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {V : Finset A} {E : Finset (Finset A)}

private theorem core_limit (u : Uniform E 4) {G : Finset (Finset A)}
    (hg : G ∈ sevenGroups V E) : (sevenCore V E G).card ≤ 3 := by
  obtain ⟨sub, size⟩ := seven_group_data hg
  obtain ⟨F, T, K, ft, _, _, eq⟩ := card_eq_three.mp size
  by_contra! large
  have full (S) (hs : S ∈ G) : sevenCore V E G = S :=
    eq_of_subset_of_card_le (seven_core_subset hs) ((u S (sub hs)).trans_le large)
  exact ft ((full F (by rw [eq]; simp)).symm.trans (full T (by rw [eq]; simp)))

/-- Count the cliques used by the groups and the vertices producing them. -/
theorem seven_grouping (u : Uniform E 4)
    (apart : ∀ G ∈ sevenGroups V E, ∀ K ∈ sevenGroups V E, G ≠ K → Disjoint G K) :
    3 * (sevenGroups V E).card ≤ E.card ∧
    (sevenHigh V E).card ≤ 3 * (sevenGroups V E).card ∧
    ((sevenHigh V E).card = 3 * (sevenGroups V E).card →
      ∀ G ∈ sevenGroups V E, (sevenCore V E G).card = 3) := by
  have count : ∑ _G ∈ sevenGroups V E, (3 : ℕ) = 3 * (sevenGroups V E).card := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  constructor
  · have inside : (sevenGroups V E).biUnion id ⊆ E :=
      biUnion_subset.mpr fun _ hg => (seven_group_data hg).1
    have dis : (↑(sevenGroups V E) : Set (Finset (Finset A))).PairwiseDisjoint id :=
      fun _ hg _ hk ne => apart _ hg _ hk ne
    refine le_trans ?_ (card_le_card inside)
    rw [card_biUnion dis, ← count]
    exact le_of_eq (sum_congr rfl fun _ hg => (seven_group_data hg).2.symm)
  have total : (sevenHigh V E).card = ∑ G ∈ sevenGroups V E, (sevenCore V E G).card :=
    card_eq_sum_card_fiberwise (f := sevenAt E) (s := sevenHigh V E) (t := sevenGroups V E)
      fun _ h => mem_image_of_mem _ h
  rw [total, ← count]
  have bound (G) (hg : G ∈ sevenGroups V E) := core_limit u hg
  exact ⟨sum_le_sum bound, (sum_eq_sum_iff_of_le bound).mp⟩

end Stars
