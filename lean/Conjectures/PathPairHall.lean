import Conjectures.PathPairRegular

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

omit [Fintype I] in
theorem perfect [Fintype Z] {E : Finset I} {p q : I → Z}
    (hp : Regular E p (b+1)) (hq : Regular E q (b+1)) :
    ∃ M ⊆ E, Regular M p 1 ∧ Regular M q 1 := by
  let A (x : Z) := (E.filter fun i => p i = x).image q
  have hall (S : Finset Z) : S.card ≤ (S.biUnion A).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [← hp.count, ← hq.count]
    refine card_le_card fun i hi => ?_
    obtain ⟨he,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨he, mem_biUnion.mpr
      ⟨p i,hs,mem_image_of_mem q (mem_filter.mpr ⟨he,rfl⟩)⟩⟩
  obtain ⟨w,hw,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have pick (x : Z) : ∃ i ∈ E, p i = x ∧ q i = w x := by
    obtain ⟨i,hi,h⟩ := mem_image.mp (hm x)
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,h⟩
  choose l hl hpl hql using pick
  refine ⟨univ.image l, image_subset_iff.mpr (fun x _ => hl x),regular_image l ?_,
    regular_image l ?_⟩
  · rw [show p ∘ l = id from funext hpl]
    exact bijective_id
  · rw [show q ∘ l = w from funext hql]
    exact ⟨hw,Finite.surjective_of_injective hw⟩
end
end PathPair
