import Conjectures.CoverProductException
import Mathlib.Data.Fintype.EquivFin

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

structure Design (V : Finset α) (M : Finset (Finset α)) (d : ℕ) : Prop where
  inside : ∀ ⦃B⦄, B ∈ M → B ⊆ V
  size : ∀ ⦃B⦄, B ∈ M → B.card = d+1
  extend : ∀ X ⊆ V, X.card = d → ∃ B ∈ M, X ⊆ B
  omitOne : ∀ ⦃x⦄, x ∈ V → ∃ B ∈ M, x ∉ B
  meet : ∀ ⦃B C⦄, B ∈ M → C ∈ M → (B ∩ C).Nonempty

theorem labeling (hn : V.card = n) (hp : 0 < n) :
    ∃ k : ℕ → α, (range n).image k = V := by
  let e := (equivFinOfCardEq hn).symm
  obtain ⟨a,_⟩ := card_pos.mp (hn.symm ▸ hp : 0 < V.card)
  let k : ℕ → α := fun i => if hi : i < n then e ⟨i,hi⟩ else a
  have hk : ∀ i : Fin n, k i.val = (e i).val := by
    intro i
    simp [k,i.isLt]
  refine ⟨k,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [hk ⟨i,mem_range.mp hi⟩]
    exact Subtype.property _
  intro hx
  obtain ⟨i,he⟩ := e.surjective ⟨x,hx⟩
  exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by rw [hk,he]⟩

theorem Design.transport {L : Finset (Finset ℕ)} (s : Design (range n) L d)
    (hn : V.card = n) (hp : 0 < n) : ∃ M, Design V M d := by
  obtain ⟨k,hk⟩ := labeling hn hp
  have hf : Set.InjOn k (range n) := card_image_iff.mp (by rw [hk,hn,card_range])
  have hu : ∀ x ∈ V, ∃ a ∈ range n, k a = x := by
    intro x hx
    rw [← hk] at hx
    exact mem_image.mp hx
  refine ⟨L.image (fun B => B.image k),?_,?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    rw [← hk]
    exact image_mono k (s.inside hb)
  · intro T ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    exact (card_image_of_injOn (hf.mono (s.inside hb))).trans (s.size hb)
  · intro X hs hc
    let U := (range n).filter (fun i => k i ∈ X)
    have ht : U ⊆ range n := filter_subset _ _
    have he : U.image k = X := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      intro hx
      obtain ⟨i,hi,rfl⟩ := hu x (hs hx)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)
    obtain ⟨B,hb,ho⟩ := s.extend U ht (by rw [← card_image_of_injOn (hf.mono ht),he,hc])
    exact ⟨B.image k,mem_image_of_mem _ hb,he ▸ image_mono k ho⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := hu x hx
    obtain ⟨B,hb,ho⟩ := s.omitOne hi
    refine ⟨B.image k,mem_image_of_mem _ hb,fun h => ?_⟩
    obtain ⟨a,ha,h'⟩ := mem_image.mp h
    exact ho (hf (s.inside hb ha) hi h' ▸ ha)
  intro T S ht hs
  obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx⟩ := s.meet ha hb
  exact ⟨k x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
    mem_image_of_mem _ (mem_inter.mp hx).2⟩⟩

end
end CoverProduct
