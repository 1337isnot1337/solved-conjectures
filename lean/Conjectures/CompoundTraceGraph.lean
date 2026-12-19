import Conjectures.CompoundTracePerfect

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


def graph (e : ↥C ≃ ↥R) := univ.image fun j : C => ((e j).val,j.val)

theorem edge (e : ↥C ≃ ↥R) (j : C) : ((e j).val,j.val) ∈ graph e :=
  mem_image_of_mem _ (mem_univ j)

theorem graph_fits (e : ↥C ≃ ↥R) : Fits R C (graph e) := by
  constructor
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(e j).property,j.property⟩
  · intro i j k hj hk
    obtain ⟨a,_,ha⟩ := mem_image.mp hj
    obtain ⟨b,_,hb⟩ := mem_image.mp hk
    have he : a = b := e.injective (Subtype.ext ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm))
    subst b
    exact (Prod.mk.inj ha).2.symm.trans (Prod.mk.inj hb).2
  intro i j k hi hk
  obtain ⟨a,_,ha⟩ := mem_image.mp hi
  obtain ⟨b,_,hb⟩ := mem_image.mp hk
  have he : a = b := Subtype.ext ((Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm)
  subst b
  exact (Prod.mk.inj ha).1.symm.trans (Prod.mk.inj hb).1

theorem graph_rows (e : ↥C ≃ ↥R) : rows (graph e) = R := by
  refine Subset.antisymm (graph_fits e).rows_sub ?_
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective (⟨i,hi⟩ : R)
  exact mem_rows.mpr ⟨j.val,by simpa only [hj] using edge e j⟩

theorem graph_cols (e : ↥C ≃ ↥R) : cols (graph e) = C := by
  refine Subset.antisymm (graph_fits e).cols_sub ?_
  intro i hi
  exact mem_cols.mpr ⟨_,edge e ⟨i,hi⟩⟩

theorem graph_inj : Function.Injective (@graph I _ R C) := by
  intro e f he
  apply Equiv.ext
  intro j
  have hm := edge e j
  rw [he] at hm
  exact Subtype.ext ((graph_fits f).col hm (edge f j))

theorem graph_weight (E : I → I → ℝ) (e : ↥C ≃ ↥R) :
    weight E 0 0 R C (graph e) = ∏ j : C, E (e j) j := by
  have hi : Function.Injective (fun j : C => ((e j).val,j.val)) :=
    fun _ _ h => Subtype.ext (Prod.mk.inj h).2
  rw [weight,graph_rows,graph_cols,graph,prod_image hi.injOn]
  simp

end
end CompoundTrace
