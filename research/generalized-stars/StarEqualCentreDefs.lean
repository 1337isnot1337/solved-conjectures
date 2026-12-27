import StarElevenBase

/-!
# The eight four-sets at one centre

The three kinds of four-sets meet the middle set in a singleton,
the repeated pair P and the exceptional pair Q, respectively.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {C W M P Q : Finset A}

/-- Four extensions of C, three uses of P, and one use of Q. -/
def sideFamily (C W M P Q : Finset A) : Finset (Finset A) :=
  W.image (fun w => insert w C) ∪ (powersetCard 2 C).image (· ∪ P) ∪ {M ∪ Q}

namespace Centre

theorem adjoin_inj (apart : Disjoint C W) :
    Set.InjOn (fun w => insert w C) (↑W : Set A) := by
  intro w hw v hv he
  change insert w C = insert v C at he
  have mem : w ∈ insert v C := he ▸ mem_insert_self _ _
  exact (mem_insert.mp mem).resolve_right (disjoint_right.mp apart hw)

theorem three_parts {X Y Z : Finset (Finset A)}
    (a : ∀ T ∈ X, (T ∩ W).card = 1)
    (b : ∀ T ∈ Y, T ∩ W = P) (c : ∀ T ∈ Z, T ∩ W = Q)
    (pp : P.card = 2) (qq : Q.card = 2) (ne : P ≠ Q) :
    (X ∪ Y ∪ Z).card = X.card + Y.card + Z.card := by
  have ab : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro T ht hy
    have one := a T ht
    rw [b T hy, pp] at one
    omega
  have ac : Disjoint X Z := by
    refine disjoint_left.mpr ?_
    intro T ht hz
    have one := a T ht
    rw [c T hz, qq] at one
    omega
  have bc : Disjoint Y Z := disjoint_left.mpr fun T ht hz =>
    ne ((b T ht).symm.trans (c T hz))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac, bc⟩), card_union_of_disjoint ab]

end Centre

/-- Each member lies in the union and contains at least two centre points. -/
theorem sideFamily_data (three : C.card = 3) (apart : Disjoint C W)
    (mc : M ⊆ C) (two : M.card = 2) (pw : P ⊆ W) (pp : P.card = 2)
    (qw : Q ⊆ W) (qq : Q.card = 2) :
    ∀ T ∈ sideFamily C W M P Q, T ⊆ C ∪ W ∧ T.card = 4 ∧ 2 ≤ (T ∩ C).card := by
  intro T ht
  rcases mem_union.mp ht with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      have out := disjoint_right.mp apart hw
      exact ⟨insert_subset (mem_union_right _ hw) subset_union_left,
        by rw [card_insert_of_notMem out, three],
        by rw [insert_inter_of_notMem out, inter_self, three]; decide⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨ec, size⟩ := mem_powersetCard.mp he
    exact ⟨union_subset_union ec pw,
      by rw [card_union_of_disjoint (apart.mono ec pw), size, pp],
      size.ge.trans (card_le_card (subset_inter subset_union_left ec))⟩
  obtain rfl := mem_singleton.mp h
  exact ⟨union_subset_union mc qw,
    by rw [card_union_of_disjoint (apart.mono mc qw), two, qq],
    two.ge.trans (card_le_card (subset_inter subset_union_left mc))⟩

/-- The three parts give four, three and one distinct members. -/
theorem sideFamily_card (three : C.card = 3) (four : W.card = 4) (apart : Disjoint C W)
    (mc : M ⊆ C) (_two : M.card = 2) (pw : P ⊆ W) (pp : P.card = 2)
    (qw : Q ⊆ W) (qq : Q.card = 2) (ne : P ≠ Q) :
    (sideFamily C W M P Q).card = 8 := by
  have inj : Set.InjOn (· ∪ P) (↑(powersetCard 2 C) : Set (Finset A)) := by
    intro e he f hf eq
    have cut {T} (ht : T ∈ powersetCard 2 C) : (T ∪ P) ∩ C = T := by
      rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powersetCard.mp ht).1,
        disjoint_iff_inter_eq_empty.mp (apart.symm.mono_left pw), union_empty]
    exact (cut he).symm.trans ((congrArg (· ∩ C) eq).trans (cut hf))
  unfold sideFamily
  refine (Centre.three_parts (W := W) ?_ ?_ ?_ pp qq ne).trans ?_
  · intro T ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    rw [insert_inter_of_mem hw, disjoint_iff_inter_eq_empty.mp apart]
    exact card_singleton _
  · intro T ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    rw [union_inter_distrib_right, inter_eq_left.mpr pw,
      disjoint_iff_inter_eq_empty.mp (apart.mono_left (mem_powersetCard.mp he).1), empty_union]
  · intro T ht
    obtain rfl := mem_singleton.mp ht
    rw [union_inter_distrib_right, inter_eq_left.mpr qw,
      disjoint_iff_inter_eq_empty.mp (apart.mono_left mc), empty_union]
  rw [card_image_of_injOn (Centre.adjoin_inj apart), card_image_of_injOn inj,
    card_singleton, card_powersetCard, three, four]
  decide

end Stars.Eleven
