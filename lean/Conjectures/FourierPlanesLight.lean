import Conjectures.FourierPlanesBasic

/-! Avoiding the heavy-pair cover guarantees that one of the other
two directions of any plane through a,b has small multiplicity. -/

namespace FourierDim.Planes
open Finset Energy
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]
variable {S : Finset G} {f : G → ℝ} {s : ℝ} {a b x y : G}

theorem light (hb : b ∈ Pairs.support f)
    (out : b ∉ Pairs.covered (heavy S s a) a f)
    (hx : x ∈ S) (hy : y ∈ S) (ax : a ≠ x) (ay : a ≠ y) (sum : x+y = a+b) :
    (r S (a+x):ℝ) ≤ s^(0.494:ℝ) ∨ (r S (a+y):ℝ) ≤ s^(0.494:ℝ) := by
  by_contra! bad
  apply out
  refine mem_filter.mpr ⟨hb,a+x,?_,a+y,?_,?_⟩
  · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨ax.symm,hx⟩,bad.1.le⟩,rfl⟩
  · exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨ay.symm,hy⟩,bad.2.le⟩,rfl⟩
  rw [Pairs.drop_two,add_comm x,add_assoc a y x,add_comm y x,sum,Pairs.drop_two]

omit [Fintype G] [Module (ZMod 2) G] in
theorem regular (out : a+b ∉ unwanted S s)
    (hx : x ∈ S) (hy : y ∈ S) (sum : x+y = a+b) :
    (E S x:ℝ) ≤ s^(1.00425:ℝ) := by
  apply le_of_not_gt
  intro h
  exact out (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hy⟩,sum⟩)

end
end FourierDim.Planes
