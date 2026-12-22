import Conjectures.UlamOddAlignClean

namespace Ulam.Odd.Align.Greedy
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U B : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f g : Fin n → Fin n} {y w : Fin n}
    {P : Batch (Fin n)}

/-- Keep track of the source rows and their column support for adding another row. -/
structure Within (Q R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (T W : Finset (Fin n)) (P : Batch (Fin n)) (g f : Fin n → Fin n)
    : Prop extends Placement Q R l P g f where
  head : ∀ p ∈ P, ∃ y ∈ W, p.1 = {y}
  cols_in : ∀ p ∈ P, p.2 ⊆ T

def single (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (y w : Fin n) (f : Fin n → Fin n) :=
  (clean T A R l w f).image fun e => (({y} : Finset _),e)

theorem single_card (A : System (Fin n)) :
    (single T A R l y w f).card = (clean T A R l w f).card :=
  card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)

theorem one (a : Rows d n C t N Q Y F T) (r : Spread d n C t z N E R U l)
    (hy : y ∈ Y) (hw : g y = w) (ym : y ∈ W) (f : Fin n → Fin n) :
    Within Q R l T W (single T (F y) R l y w f) g f := by
  subst w
  have eq (e) : output g f ({y},e) = {g y} ∪ e.image f := by simp only [output,image_singleton]
  have sz (e) (h : e ∈ clean T (F y) R l (g y) f) : ({g y} : Finset _).card + e.card = d+1 := by
    rw [card_singleton,(a.row y hy).uniform _ (mem_filter.mp (mem_filter.mp h).1).1,add_comm]
  constructor
  · constructor
    · intro p hp
      obtain ⟨e,h,rfl⟩ := mem_image.mp hp
      have v := (mem_link.mp (a.src y hy (mem_filter.mp (mem_filter.mp h).1).1)).2
      simpa only [input,singleton_union] using v
    · intro p hp
      obtain ⟨e,h,rfl⟩ := mem_image.mp hp
      exact disjoint_singleton_left.mpr (mem_link.mp
        (a.src y hy (mem_filter.mp (mem_filter.mp h).1).1)).1
    · intro p hp
      obtain ⟨e,h,rfl⟩ := mem_image.mp hp
      rw [eq]
      exact (mem_filter.mp (mem_filter.mp h).1).2
    · intro p hp
      obtain ⟨e,h,rfl⟩ := mem_image.mp hp
      simp only [image_singleton]
      exact (hit.full r.uniform (sz _ h) (mem_filter.mp (mem_filter.mp h).1).2).1
    · intro p hp x hx q hq u hu _
      obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hq
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hu).symm
    · intro p hp x hx q hq u hu e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hi).2.1 x hx u
        (a.cols _ hy _ (mem_filter.mp (mem_filter.mp hj).1).1 hu) e
    intro p hp q hq ne
    obtain ⟨e,h,rfl⟩ := mem_image.mp hp
    obtain ⟨v,k,rfl⟩ := mem_image.mp hq
    change Disjoint (l (output g f ({y},e))) (l (output g f ({y},v)))
    rw [eq,eq]
    by_contra dis
    obtain ⟨u,t⟩ := mem_filter.mp (mem_filter.mp k).1
    exact (mem_filter.mp h).2.2 v (mem_erase.mpr ⟨fun g => ne (by rw [g]),u⟩) ⟨t,dis⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact ⟨y,ym,rfl⟩
  intro p hp
  obtain ⟨e,h,rfl⟩ := mem_image.mp hp
  exact a.cols y hy e (mem_filter.mp (mem_filter.mp h).1).1

end
end Ulam.Odd.Align.Greedy
