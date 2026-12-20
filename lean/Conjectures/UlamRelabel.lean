import Conjectures.UlamIndex

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

abbrev StarVertex (s : ℕ) := Option (Fin s × Fin 2)

def ray {s : ℕ} (i : Fin s) : Finset (StarVertex s) :=
  insert none (univ.image (fun j => some (i,j)))

def rays (s : ℕ) : System (StarVertex s) := univ.image ray

theorem card_rays (s : ℕ) : (rays s).card = s := by
  have inj : Injective (ray (s:=s)) := by
    intro i j e
    have h : some (i,0) ∈ ray j := by
      rw [← e]
      exact mem_insert_of_mem (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
    have a := (mem_insert.mp h).resolve_left (by simp)
    obtain ⟨k,_,hk⟩ := mem_image.mp a
    exact (congrArg Prod.fst (Option.some.inj hk)).symm
  rw [rays,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

variable {V : Type} [DecidableEq V] {A : System V} {x : V} {s : ℕ}

theorem lift_rays (f : Fin s × Fin 2 ↪ V)
    (rows : ∀ i, univ.image (fun j => f (i,j)) ∈ link A x) :
    ∃ a : StarVertex s ↪ V, ∀ e ∈ rays s, e.map a ∈ A := by
  have other (i : Fin s) (j : Fin 2) : x ≠ f (i,j) :=
    fun h => (mem_link.mp (rows i)).1 (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
  let g : StarVertex s → V := fun o => o.elim x f
  have hi : Injective g := by
    rintro (_|⟨i,j⟩) (_|⟨k,l⟩) h
    · rfl
    · exact False.elim (other k l h)
    · exact False.elim (other i j h.symm)
    exact congrArg some (f.injective h)
  refine ⟨⟨g,hi⟩,?_⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [ray,map_eq_image,image_insert,image_image]
  exact (mem_link.mp (rows i)).2

end
end Ulam
