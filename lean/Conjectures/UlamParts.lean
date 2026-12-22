import Conjectures.UlamDefs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples

variable [DecidableEq V] {f : Fin 3 × X ↪ V}

def edge (f : Fin 3 × X ↪ V) (w : Fin 3 → X) : Finset V :=
  univ.image fun i => f (i,w i)

theorem edge_card (w : Fin 3 → X) : (edge f w).card = 3 := by
  have h : Injective (fun i => f (i,w i)) := fun _ _ e => (Prod.mk.inj (f.injective e)).1
  rw [edge,card_image_of_injective _ h,card_univ,Fintype.card_fin]

theorem edge_get {w : Fin 3 → X} {i : Fin 3} {x : X} :
    f (i,x) ∈ edge f w ↔ x = w i := by
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,e'⟩ := Prod.mk.inj (f.injective e)
    exact e'.symm
  · rintro rfl
    exact mem_image_of_mem _ (mem_univ _)

theorem edge_inj (f : Fin 3 × X ↪ V) : Injective (edge f) := by
  intro w z h
  funext i
  apply (edge_get (f := f)).mp
  rw [← h]
  exact edge_get.mpr rfl

def family [Fintype I] (f : Fin 3 × X ↪ V) (w : I → Fin 3 → X) : System V :=
  univ.image (fun i => edge f (w i))

theorem family_ok [Fintype I] {w : I → Fin 3 → X} (h : Injective w) :
    Triple (family f w) ∧ (family f w).card = Fintype.card I := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact edge_card _
  · exact (card_image_of_injective _ ((edge_inj f).comp h)).trans card_univ

end Examples
end
end Ulam
