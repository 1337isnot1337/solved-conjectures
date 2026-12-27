import GPEndpointUpper
import GPMiddleStart

/-!
# Capacity of a clique joined through a single vertex

On the clique, order neighbours of q before non-neighbours. This
allows q to be a sink on the entire clique together with q. For
the upper bound, a single neighbour of q in the clique suffices.
-/

namespace GPInterval.Rank.Pair
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {W B : Finset V} {q : V}

/-- Add a clique to an optimal anchored selection on W together with q. -/
theorem dual_floor (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint W B) (sep : ∀ x ∈ W, ∀ y ∈ B, ¬ U x y)
    (qw : q ∉ W) (qb : q ∉ B) (cl : Clique U B) :
    anchoredCap U q (insert q W) + B.card ≤ cap U (insert q (W ∪ B)) := by
  obtain ⟨D, o, key, step⟩ := key_order sym loopless (fun v => if U v q then 1 else 0)
  have tr : TransitiveOn D B := by
    intro u hu v _ z hz uv vz
    obtain ⟨ne, forward⟩ := step _ _ _ uv vz
    exact forward (cl _ hu _ hz ne)
  obtain ⟨E, oe, te, _, sink⟩ := insert_sink sym loopless o tr q (by
    intro u _ _ v _ uv vq
    by_contra uq
    simpa [uq, vq] using key _ _ uv)
  have b := anchored_le (Subset.refl _) (show Anchored U q (insert q B) from
    ⟨E, oe, te, fun _ x _ => sink x⟩)
  rw [card_insert_of_notMem qb] at b
  have w := anchored_step o q q W
  rw [anchored_ordinary o qw] at w
  obtain ⟨T, sub, ⟨F, of', tf, _⟩, size⟩ := anchored_max o q (insert q (W ∪ B))
  have h := trans_bound of' sub tf
  have cb := clique_cap sym loopless cl
  rcases assign_endpoint sym o dis sep qw qb with left | right <;> omega

/-- Discard every vertex of B except one meeting q. The remaining
vertex is a leaf, so its presence costs at most one over the
anchored capacity. -/
theorem dual_ceiling (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint W B) (sep : ∀ x ∈ W, ∀ y ∈ B, ¬ U x y)
    (qb : q ∉ B) (adj : ∃ b ∈ B, U b q) :
    cap U (insert q (W ∪ B)) ≤ anchoredCap U q (insert q W) + B.card := by
  obtain ⟨b, hb, bq⟩ := adj
  have bw : b ∉ W := disjoint_right.mp dis hb
  have out : b ∉ insert q W := by simp [bw, show b ≠ q by rintro rfl; contradiction]
  have only (v : V) (hv : v ∈ insert q W) : U b v ↔ v = q := by
    rcases mem_insert.mp hv with rfl | vw
    · exact iff_of_true bq rfl
    exact iff_of_false (fun bv => sep _ vw _ hb ((sym _ _).mp bv))
      (fun e => sep _ vw _ hb ((sym _ _).mp (e.symm ▸ bq)))
  have bound := middle_anchor_ge sym loopless out only
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have sub : insert b (insert q W) ⊆ insert q (W ∪ B) :=
    insert_subset (mem_insert_of_mem (mem_union_right _ hb))
      (insert_subset_insert _ subset_union_left)
  have large := cap_growth U D o _ _ sub
  have rest : insert q (W ∪ B) \ insert b (insert q W) ⊆ B.erase b := by
    intro v hv
    obtain ⟨h, no⟩ := mem_sdiff.mp hv
    simp only [mem_insert, not_or] at no
    exact mem_erase.mpr ⟨no.1, (mem_union.mp ((mem_insert.mp h).resolve_left no.2.1)).resolve_left
      no.2.2⟩
  have := card_le_card rest
  have := card_erase_add_one hb
  omega

end GPInterval.Rank.Pair
