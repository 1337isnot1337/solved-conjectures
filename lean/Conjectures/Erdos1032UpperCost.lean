import Conjectures.Erdos1032UpperDefs

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

/-- Every lost occurrence of a color at a different vertex costs
one unit of the list potential. -/
theorem mass_drop (sub : J ⊆ I)
    (drop : ∀ x ∈ S, ∃ a ∈ palette I f x, a ∉ palette J f x) :
    mass J f + S.card ≤ mass I f := by
  have step (x) (_ : x ∈ (univ : Finset (Fin n))) :
      (palette J f x).card + (if x ∈ S then 1 else 0) ≤ (palette I f x).card := by
    by_cases m : x ∈ S
    · rw [ite_eq_left m]
      obtain ⟨a,h,k⟩ := drop x m
      exact card_lt_card ⟨palette_mono sub,fun z => k (z h)⟩
    rw [ite_eq_right m,add_zero]
    exact card_le_card (palette_mono sub)
  have h := sum_le_sum step
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  simpa only [mass,filter_mem_eq_inter,univ_inter] using h

def Stable (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n) :=
  ∀ x, (palette I f x).card = 3 → ∀ y, G.Adj x y → 2 ≤ (palette I f y).card

theorem reduce (e : Errors G I f) (unstable : ¬Stable G I f) :
    ∃ J ⊆ I, mass J f < mass I f ∧ I.card ≤ J.card+2 := by
  unfold Stable at unstable
  push Not at unstable
  obtain ⟨x,h,y,adj,w⟩ := unstable
  have low : (palette I f y).card ≤ 1 := by omega
  have ex : (palette I f x).Nonempty := card_pos.mp (by omega)
  obtain ⟨_,z⟩ := ex
  obtain ⟨i,m,_⟩ := mem_image.mp z
  let a := f i y
  have all (u) (r : u ∈ I) : f u y = a := card_le_one.mp low _ (avail r f y) _ (avail m f y)
  have full : palette I f x = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [h,card_univ,Fintype.card_fin])
  let J := I.filter fun u => f u x ≠ a
  have drop : a ∉ palette J f x := by
    intro v
    obtain ⟨u,r,q⟩ := mem_image.mp v
    exact (mem_filter.mp r).2 q
  refine ⟨J,filter_subset _ _,?_,?_⟩
  · have s : ∀ v ∈ ({x} : Finset _), ∃ b ∈ palette I f v, b ∉ palette J f v := by
      intro v g
      rw [mem_singleton] at g
      subst v
      exact ⟨a,by rw [full]; exact mem_univ _,drop⟩
    have l := mass_drop (show J ⊆ I from filter_subset _ _) s
    rw [card_singleton] at l
    exact l
  have cover : I ⊆ J ∪ I.filter fun u => f u x = f u y := by
    intro u hu
    by_cases k : f u x = a
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,k.trans (all _ hu).symm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hu,k⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl (e _ _ adj)))

end
end Erdos1032.Upper
