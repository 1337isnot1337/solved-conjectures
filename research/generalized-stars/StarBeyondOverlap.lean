import StarBeyondDefs

/-!
# Intersecting edges of a uniform family with short vertex links

Two edges with a common vertex together fit in its closed neighbourhood.
If each such pair differs in fewer than half the points of either edge,
intersection is transitive and the components have disjoint vertex sets.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {X Y : Finset A}
    {k r : ℕ}

/-- The vertices added by a neighbour of X lie in a single link block with X. -/
theorem touching_diff (size : Uniform E r) (cap : ShortLinks E 1 k)
    (hx : X ∈ E) (hy : Y ∈ touching E X) : (Y \ X).card ≤ k+1-r := by
  obtain ⟨he, meet⟩ := mem_filter.mp hy
  obtain ⟨v, vx, vy⟩ := not_disjoint_iff.mp meet
  have sub : X ∪ Y ⊆ linkBlock E {v} := union_subset
    (subset_linkBlock_of_edge hx (singleton_subset_iff.mpr vx))
    (subset_linkBlock_of_edge he (singleton_subset_iff.mpr vy))
  have bound := (card_le_card sub).trans (cap.block_card_le (card_singleton v))
  have count := card_sdiff_add_card_eq_card (show X ⊆ X ∪ Y from subset_union_left)
  rw [union_sdiff_left, size X hx] at count
  omega

/-- An edge missing X cannot meet any edge touching X. Otherwise those two
disjoint edges would each contain more than half of a common neighbour. -/
theorem zone_disjoint (size : Uniform E r) (cap : ShortLinks E 1 k)
    (wide : 3*(k+1-r) < k+1) (hx : X ∈ E) (hy : Y ∈ E) (out : Y ∉ touching E X) :
    Disjoint Y (zone E X) := by
  have apart : Disjoint X Y := by
    by_contra meet
    exact out (mem_filter.mpr ⟨hy, meet⟩)
  apply disjoint_left.mpr
  intro v vy vz
  obtain ⟨Z, hz, zv⟩ := mem_biUnion.mp vz
  have yz : Z ∈ touching E Y :=
    mem_filter.mpr ⟨(mem_filter.mp hz).1, not_disjoint_iff.mpr ⟨v, vy, zv⟩⟩
  have cover : Z ⊆ (Z \ X) ∪ (Z \ Y) := by
    intro a ha
    by_cases ax : a ∈ X
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, disjoint_left.mp apart ax⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha, ax⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [size Z (mem_filter.mp hz).1] at bound
  have dx := touching_diff size cap hx hz
  have dy := touching_diff size cap hy yz
  omega

end Stars
