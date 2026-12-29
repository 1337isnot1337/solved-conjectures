import StarSharpDefs

/-! # Maximum omissions under row and column restrictions -/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V]
  {I T : Finset V} {X Y : Finset ι} {C : ι → Finset V}

theorem choose_miss {q j : ℕ} (many : I.card+q+j ≤ X.card)
    (bad : ¬ ∀ i ∈ X, Disjoint I (C i)) :
    ∃ s, MaxMiss I X C s ∧ Fit q j I.card X.card s := by
  push Not at bad
  obtain ⟨i, hi, bad⟩ := bad
  obtain ⟨x, hx, hcx⟩ := not_disjoint_iff.mp bad
  obtain ⟨k, hk, least⟩ := exists_min_image X (fun a => (I \ C a).card) ⟨i, hi⟩
  have proper : I \ C i ⊂ I :=
    ⟨sdiff_subset, fun back => (mem_sdiff.mp (back hx)).2 hcx⟩
  have lt := (least i hi).trans_lt (card_lt_card proper)
  refine ⟨I.card - (I \ C k).card, ⟨⟨k, hk, by omega⟩, ?_⟩,
    ⟨by omega, Nat.sub_le _ _, many⟩⟩
  intro a ha
  have := least a ha
  omega

theorem miss_le {s u : ℕ} (mi : MaxMiss I X C s) (child : MaxMiss T Y C u)
    (sub : T ⊆ I) (rows : Y ⊆ X) : u ≤ s := by
  obtain ⟨i,hi,eq⟩ := child.1
  have bound := mi.2 i (rows hi)
  have count := card_le_card (show T ∩ C i ⊆ I ∩ C i from inter_subset_inter_right sub)
  have ct := card_sdiff_add_card_inter T (C i)
  have ci := card_sdiff_add_card_inter I (C i)
  omega

end Stars.Extras.Sharp
