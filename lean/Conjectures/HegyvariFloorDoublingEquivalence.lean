import Conjectures.HegyvariFloorDoublingAlignment
import Conjectures.HegyvariFloorDoublingObstructions

/-!
# Reduction of strong completeness to indexed completeness

The two obstructions concern actual values. Delete every value occurring
in either initial segment and then assign each selected value to just one
occurrence. This proves the converse to the distinct-values reduction.
The positive indexed-completeness theorem is a separate step.
-/

namespace HegyvariFloorDoubling

private theorem choose_indices (f g : ℕ → ℕ) (N : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, PositiveRayUnion f g x ∧
      x ∉ (Finset.range N).image f ∪ (Finset.range N).image g) :
    ∃ xs ys : List ℕ, xs.Nodup ∧ ys.Nodup ∧
      (∀ i ∈ xs, N ≤ i ∧ f i ∈ S) ∧ (∀ i ∈ ys, N ≤ i ∧ g i ∈ S) ∧
      (xs.map f).sum + (ys.map g).sum = ∑ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], [], by simp⟩
  | @insert x S hx ih =>
    obtain ⟨xs, ys, hx', hy', hsx, hsy, he⟩ := ih fun _ h => hs _ (Finset.mem_insert_of_mem h)
    obtain ⟨⟨_, hr⟩, hd⟩ := hs x (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hx, ← he]
    rcases hr with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hn : N ≤ i := le_of_not_gt fun h => hd (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, hi⟩))
      refine ⟨i :: xs, ys, List.nodup_cons.mpr ⟨fun h => hx (hi ▸ (hsx i h).2), hx'⟩, hy', ?_, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hn, hi.symm ▸ Finset.mem_insert_self _ _⟩
        · exact ⟨(hsx k hk).1, Finset.mem_insert_of_mem (hsx k hk).2⟩
      · exact fun k hk => ⟨(hsy k hk).1, Finset.mem_insert_of_mem (hsy k hk).2⟩
      · simp [hi, add_assoc]
    · have hn : N ≤ i := le_of_not_gt fun h => hd (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, hi⟩))
      refine ⟨xs, i :: ys, hx', List.nodup_cons.mpr ⟨fun h => hx (hi ▸ (hsy i h).2), hy'⟩, ?_, ?_, ?_⟩
      · exact fun k hk => ⟨(hsx k hk).1, Finset.mem_insert_of_mem (hsx k hk).2⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hn, hi.symm ▸ Finset.mem_insert_self _ _⟩
        · exact ⟨(hsy k hk).1, Finset.mem_insert_of_mem (hsy k hk).2⟩
      · simp [hi, add_left_comm]

theorem indexed_of_strong {f g : ℕ → ℕ} (h : StrongCompleteValues (PositiveRayUnion f g)) :
    IndexedTailComplete f g := by
  intro N
  obtain ⟨M, hM⟩ := h ((Finset.range N).image f ∪ (Finset.range N).image g)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨S, hs, he⟩ := hM m hm
  obtain ⟨xs, ys, hx, hy, hxs, hys, hs'⟩ := choose_indices f g N S hs
  exact ⟨xs, ys, hx, hy, fun i hi => (hxs i hi).1, fun i hi => (hys i hi).1, hs'.trans he⟩

/-- The remaining positive assertion is indexed completeness of the two rays
on every common tail when the obstructions are absent. -/
theorem strong_complete_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrongCompleteValues (PositiveRayUnion (floorRay a) (floorRay b)) ↔
      NonPowerTwoRatio a b ∧ (¬ Dyadic a ∨ ¬ Dyadic b) ∧
        IndexedTailComplete (floorRay a) (floorRay b) := by
  constructor
  · intro hs
    refine ⟨fun z hz => not_strongComplete_power_ratio ha hb z hz hs, ?_, indexed_of_strong hs⟩
    exact or_iff_not_imp_left.mpr fun h h' => not_strongComplete_two_dyadics (not_not.mp h) h' hs
  · rintro ⟨hr, _, ht⟩ F
    obtain ⟨M, hM⟩ := floorRays_strongComplete_of_indexed ha hb hr ht F.toList
    refine ⟨M, fun m hm => ?_⟩
    obtain ⟨xs, hn, he, hs⟩ := hM m hm
    refine ⟨xs.toFinset, ?_, ?_⟩
    · intro x hx
      obtain ⟨hp, hF⟩ := hs x (List.mem_toFinset.mp hx)
      exact ⟨hp, fun hf => hF (Finset.mem_toList.mpr hf)⟩
    · rw [List.sum_toFinset _ hn]
      simpa using he

end HegyvariFloorDoubling
