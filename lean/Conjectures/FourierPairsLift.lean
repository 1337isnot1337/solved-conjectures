import Conjectures.FourierPairsSupported

/-! Transport a pair cover through an additive map. If a summand
becomes zero, its image is recorded as a translated single label. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    [AddCommGroup G] [AddCommGroup H] {p : G → H}

omit [Fintype G] [Fintype H] [DecidableEq G] in
theorem map_pair (add : ∀ x y, p (x+y) = p x + p y) {L : Finset G} {z x : G}
    (h : Represented L z x) :
    Represented ((L.image p).erase 0) (p z) (p x) ∨ p x ∈ L.image (fun a => p z+p a) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  rw [add,add]
  by_cases az : p a = 0
  · exact Or.inr (mem_image.mpr ⟨b,hb,by rw [az,add_zero]⟩)
  by_cases bz : p b = 0
  · exact Or.inr (mem_image.mpr ⟨a,ha,by rw [bz,add_zero]⟩)
  exact Or.inl ⟨p a,mem_erase.mpr ⟨az,mem_image_of_mem _ ha⟩,
    p b,mem_erase.mpr ⟨bz,mem_image_of_mem _ hb⟩,rfl⟩

theorem push_cover (add : ∀ x y, p (x+y) = p x + p y) (L : Finset G) (z : G) (f : G → ℝ) :
    (covered L z f).card ≤ (covered ((L.image p).erase 0) (p z) (push p f)).card +
      2*((support f).card - ((support f).image p).card) + L.card := by
  let C := covered L z f
  let P := covered ((L.image p).erase 0) (p z) (push p f)
  let T := (support f \ C).image p
  let W := L.image (fun a => p z+p a)
  have sub : support (push p f) ⊆ P ∪ T ∪ W := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (push_subset p f hy)
    by_cases inC : x ∈ C
    · rcases map_pair add (mem_filter.mp inC).2 with rep|single
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,rep⟩))
      exact mem_union_right _ single
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem p (mem_sdiff.mpr ⟨hx,inC⟩)))
  have cap : (support (push p f)).card ≤ P.card + ((support f).card-C.card) + L.card := calc
    _ ≤ (P ∪ T ∪ W).card := card_le_card sub
    _ ≤ (P.card + T.card) + W.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := by
      rw [← card_sdiff_of_subset (show C ⊆ support f from filter_subset _ _)]
      exact Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
  have nc : C.card ≤ (support f).card := card_le_card (filter_subset _ _)
  have gap := cost p f
  change C.card ≤ P.card + 2*((support f).card - ((support f).image p).card) + L.card
  omega

end
end FourierDim.Pairs
