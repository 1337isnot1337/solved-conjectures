import Conjectures.PCFCouplePartial

/-! Compare two palettes after deleting colors contributed by
two indexed families. Only exceptional indices and indices outside
the intersection contribute to the additional discrepancy. -/

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C D : Type} [DecidableEq V] [DecidableEq C] [DecidableEq D]

def couplingResidual (A : Finset D) (f : V → Option D) (S : Finset V) :=
  A.filter fun c => ∀ y ∈ S, f y ≠ some c

theorem lift_residual (A : Finset C) (f : V → Option C) (S : Finset V) :
    liftSet V (A \ used A f S) =
      couplingResidual (liftSet V A) (fun y => (f y).map Sum.inl) S := by
  ext z
  rcases z with c|i
  · simp only [mem_liftSet,mem_sdiff,used,mem_filter,couplingResidual]
    constructor
    · rintro ⟨hc,no⟩
      refine ⟨hc,fun y hy eq => no ⟨hc,y,hy,?_⟩⟩
      cases h : f y <;> simp_all
    rintro ⟨hc,no⟩
    refine ⟨hc,fun ⟨_,y,hy,e⟩ => no y hy ?_⟩
    rw [e,Option.map_some]
  simp [couplingResidual]

theorem residual_loss {S T X : Finset V} (A B : Finset D) {f g : V → Option D}
    (ok : ∀ y ∈ S ∩ T, y ∉ X → f y = g y) :
    (couplingResidual A f S \ couplingResidual B g T).card ≤
      (A \ B).card + ((T \ S).card + X.card) := by
  let R := couplingResidual A f S \ couplingResidual B g T
  let c : D ↪ Option D := ⟨some,fun _ _ e => Option.some.inj e⟩
  have sub : R.map c ⊆ (A \ B).map c ∪ ((T \ S) ∪ X).image g := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    obtain ⟨am,fresh⟩ := mem_filter.mp m
    by_cases b : i ∈ B
    · have ex : ∃ y ∈ T, g y = some i := by
        by_contra! all
        exact n (mem_filter.mpr ⟨b,all⟩)
      obtain ⟨y,hy,e⟩ := ex
      apply mem_union_right
      refine mem_image.mpr ⟨y,?_,e⟩
      by_cases h : y ∈ S
      · refine mem_union_right _ (by_contradiction fun nx => ?_)
        exact fresh y h ((ok y (mem_inter.mpr ⟨h,hy⟩) nx).trans e)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_map.mpr ⟨i,mem_sdiff.mpr ⟨am,b⟩,rfl⟩)
  have card := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map,card_map] at card
  exact card.trans (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _)

end
end PCF
