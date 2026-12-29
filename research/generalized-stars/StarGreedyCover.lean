import StarGreedyDefs

/-!
# Preselecting rows for the greedy specification

Use at most one row per coverable point of X. The points missed by
every row can be removed from the ground set in the intersection
problem and restored when counting the final intersection.
-/

namespace Stars.Extras
open Finset

variable {r b : ℕ} {I X : Finset (Fin r)}

/-- A single row witnessing each coverable point suffices, with
repeated witnesses counted only once. -/
private theorem preselect (O X : Finset (Fin r)) (F : Fin r → Finset (Fin r)) :
    ∃ P ⊆ O, P.card + (X \ O.biUnion F).card ≤ X.card ∧
      X \ P.biUnion F ⊆ X \ O.biUnion F := by
  classical
  let L := X \ O.biUnion F
  have pick (x : Fin r) : ∃ y, x ∈ X \ L → y ∈ O ∧ x ∈ F y := by
    by_cases hx : x ∈ O.biUnion F
    · obtain ⟨y, hy, xy⟩ := mem_biUnion.mp hx
      exact ⟨y, fun _ => ⟨hy, xy⟩⟩
    exact ⟨x, fun h => ((mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, hx⟩)).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp pick
  refine ⟨(X \ L).image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hf x hx).1
  · have le : ((X \ L).image f).card ≤ (X \ L).card := card_image_le
    exact (Nat.add_le_add_right le L.card).trans_eq
      (card_sdiff_add_card_eq_card (show L ⊆ X from sdiff_subset))
  intro x hx
  obtain ⟨xx, miss⟩ := mem_sdiff.mp hx
  by_contra xl
  have hit : x ∈ X \ L := mem_sdiff.mpr ⟨xx, xl⟩
  exact miss (mem_biUnion.mpr ⟨f x, mem_image_of_mem _ hit, (hf x hit).2⟩)

/-- Select rows with the required shift and at least one extra row
per point of X left uncovered. Each extra row contains the entire
intersection, including those permanently uncovered points. -/
theorem cover_rows (rows : GreedyRows r) (rank : 2*b < r) (sub : X ⊆ I)
    (few : I.card + X.card ≤ b) (F : Fin r → Finset (Fin r)) :
    ∃ P ⊆ Iᶜ, (I \ P.biUnion F).card + (r-b-I.card) = P.card ∧
      ∃ Y ⊆ Iᶜ \ P, (X \ P.biUnion F).card ≤ Y.card ∧
        ∀ y ∈ Y, Disjoint (I \ P.biUnion F) (F y) := by
  let L := X \ Iᶜ.biUnion F
  obtain ⟨P, out, bound, covers⟩ := preselect Iᶜ X F
  change P.card + L.card ≤ X.card at bound
  let J := (I \ P.biUnion F) \ L
  let d := r-b-I.card + L.card - P.card
  have li : L ⊆ I := sdiff_subset.trans sub
  have sizeJ : J.card + L.card ≤ I.card := by
    have le : J ⊆ I \ L := fun _ hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    exact (Nat.add_le_add_right (card_le_card le) _).trans_eq (card_sdiff_add_card_eq_card li)
  have shift : 2 * L.card + 1 ≤ d := by unfold d; omega
  have many : J.card + d + L.card ≤ (Iᶜ \ P).card := by
    have total := card_sdiff_add_card_eq_card out
    rw [card_compl, Fintype.card_fin] at total
    unfold d
    omega
  obtain ⟨Q, qout, _, count, Y, inside, extra, disj⟩ := rows J (Iᶜ \ P) F L.card d shift many
  have allOut : P ∪ Q ⊆ Iᶜ := union_subset out (qout.trans sdiff_subset)
  have remain : (I \ (P ∪ Q).biUnion F) \ L = J \ Q.biUnion F := by
    rw [union_biUnion]
    ext x
    simp [J, not_or, and_assoc, and_left_comm, and_comm]
  have kept : L ⊆ I \ (P ∪ Q).biUnion F := by
    intro x hx
    exact mem_sdiff.mpr ⟨li hx, fun hit =>
      (mem_sdiff.mp hx).2 (biUnion_subset_biUnion_of_subset_left F allOut hit)⟩
  refine ⟨P ∪ Q, allOut, ?_, Y, ?_, ?_, ?_⟩
  · have total := card_sdiff_add_card_eq_card kept
    rw [remain] at total
    have sep : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (qout hq)).2 hp
    rw [card_union_of_disjoint sep]
    unfold d at count
    omega
  · intro y hy
    obtain ⟨yp, yq⟩ := mem_sdiff.mp (inside hy)
    obtain ⟨yo, fresh⟩ := mem_sdiff.mp yp
    exact mem_sdiff.mpr ⟨yo, fun h => (mem_union.mp h).elim fresh yq⟩
  · rw [extra]
    apply card_le_card
    intro x hx
    apply covers
    obtain ⟨xx, miss⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨xx, fun h =>
      miss (biUnion_subset_biUnion_of_subset_left F subset_union_left h)⟩
  intro y hy
  have yo := (mem_sdiff.mp (mem_sdiff.mp (inside hy)).1).1
  refine disjoint_left.mpr fun x hx hit => disjoint_left.mp (disj y hy) ?_ hit
  rw [← remain]
  exact mem_sdiff.mpr ⟨hx, fun xl => (mem_sdiff.mp xl).2 (mem_biUnion.mpr ⟨y, yo, hit⟩)⟩

end Stars.Extras
