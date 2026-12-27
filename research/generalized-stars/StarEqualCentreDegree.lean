import StarEqualCentreDefs

/-!
# Degrees at the middle points

A middle point sees three triples from the centre pairs. Membership in
P gives three more, and membership in Q gives another two. Their middle
parts distinguish the three contributions even when P and Q intersect.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {C W D M P Q : Finset A} {w : A}
    {H : Finset (Finset A)}

private def atPair (D P : Finset A) (w : A) :=
  (D.filter fun _ => w ∈ P).image (fun y => insert y P)

private theorem pair_data (apart : Disjoint C W) (dc : D ⊆ C) (pw : P ⊆ W)
    (hit : ∀ y ∈ D, insert y P ∈ H) (w : A) :
    (atPair D P w).card = (if w ∈ P then D.card else 0) ∧
    (∀ T ∈ atPair D P w, T ∩ W = P) ∧
    atPair D P w ⊆ (H.filter fun T => ¬ Disjoint T C ∧ T ⊆ C ∪ W).filter ({w} ⊆ ·) := by
  have dis := apart.mono dc pw
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : w ∈ P
    · simpa [atPair, h] using card_image_of_injOn (Centre.adjoin_inj dis.symm)
    simp [atPair, h]
  · intro T ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    rw [insert_inter_of_notMem (disjoint_left.mp apart (dc (mem_filter.mp hy).1)),
      inter_eq_left.mpr pw]
  intro T ht
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  obtain ⟨mem, use⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hit y mem,
    not_disjoint_iff.mpr ⟨y, mem_insert_self .., dc mem⟩,
    insert_subset (mem_union_left _ (dc mem)) (pw.trans subset_union_right)⟩,
    singleton_subset_iff.mpr (mem_insert_of_mem use)⟩

/-- Count the triples at a middle point which meet C and stay within this side. -/
theorem sideFamily_degree [Fintype A] (three : C.card = 3) (apart : Disjoint C W)
    (mc : M ⊆ C) (two : M.card = 2) (pw : P ⊆ W) (pp : P.card = 2)
    (qw : Q ⊆ W) (qq : Q.card = 2) (ne : P ≠ Q)
    (incl : sideFamily C W M P Q ⊆ cliques H 2 4) (w : A) (hw : w ∈ W) :
    3 + (if w ∈ P then 3 else 0) + (if w ∈ Q then 2 else 0) ≤
      linkDegree (H.filter fun T => ¬ Disjoint T C ∧ T ⊆ C ∪ W) {w} := by
  have byP (y : A) (hy : y ∈ C) : insert y P ∈ H := by
    obtain ⟨e, ye, ec, size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hy)
      (by simp : ({y} : Finset A).card ≤ 2) (by omega)
    have hit : e ∪ P ∈ sideFamily C W M P Q :=
      mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨e, mem_powersetCard.mpr ⟨ec, size⟩, rfl⟩))
    exact (mem_filter.mp (incl hit)).2 (mem_powersetCard.mpr
      ⟨insert_subset (mem_union_left _ (singleton_subset_iff.mp ye)) subset_union_right,
        by rw [card_insert_of_notMem (disjoint_left.mp (apart.mono_right pw) hy), pp]⟩)
  have byQ (y : A) (hy : y ∈ M) : insert y Q ∈ H := by
    have hit : M ∪ Q ∈ sideFamily C W M P Q := mem_union_right _ (mem_singleton_self _)
    exact (mem_filter.mp (incl hit)).2 (mem_powersetCard.mpr
      ⟨insert_subset (mem_union_left _ hy) subset_union_right,
        by rw [card_insert_of_notMem (disjoint_left.mp (apart.mono mc qw) hy), qq]⟩)
  obtain ⟨pc, cutP, subP⟩ := pair_data apart Subset.rfl pw byP w
  obtain ⟨qc, cutQ, subQ⟩ := pair_data apart mc qw byQ w
  let X := (powersetCard 2 C).image (insert w)
  have out := disjoint_right.mp apart hw
  have xc : X.card = 3 := by
    have inj : Set.InjOn (insert w) (↑(powersetCard 2 C) : Set (Finset A)) := by
      intro e he f hf eq
      simpa only [erase_insert (fun h => out ((mem_powersetCard.mp he).1 h)),
        erase_insert (fun h => out ((mem_powersetCard.mp hf).1 h))] using
        congrArg (fun T : Finset A => T.erase w) eq
    unfold X
    rw [card_image_of_injOn inj, card_powersetCard, three]
    decide
  have cut (T) (ht : T ∈ X) : (T ∩ W).card = 1 := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    rw [insert_inter_of_mem hw,
      disjoint_iff_inter_eq_empty.mp (apart.mono_left (mem_powersetCard.mp he).1)]
    exact card_singleton _
  have subX : X ⊆ (H.filter fun T => ¬ Disjoint T C ∧ T ⊆ C ∪ W).filter ({w} ⊆ ·) := by
    intro T ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    obtain ⟨ec, size⟩ := mem_powersetCard.mp he
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < e.card by omega)
    have hit : insert w C ∈ sideFamily C W M P Q :=
      mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨w, hw, rfl⟩))
    have host : insert w e ∈ H :=
      (mem_filter.mp (incl hit)).2 (mem_powersetCard.mpr ⟨insert_subset_insert w ec,
        by rw [card_insert_of_notMem (fun h => out (ec h)), size]⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨host,
      not_disjoint_iff.mpr ⟨y, mem_insert_of_mem hy, ec hy⟩,
      insert_subset (mem_union_right _ hw) (ec.trans subset_union_left)⟩,
      singleton_subset_iff.mpr (mem_insert_self ..)⟩
  have bound := card_le_card (union_subset (union_subset subX subP) subQ)
  rw [Centre.three_parts cut cutP cutQ pp qq ne, xc, pc, qc, three, two] at bound
  exact bound

end Stars.Eleven
