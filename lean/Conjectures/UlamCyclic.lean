import Conjectures.UlamParts
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples

variable [DecidableEq V] {f : Fin 3 × X ↪ V} [AddCancelMonoid X]

def cyclic (p : X × X) : Fin 3 → X := ![p.1,p.2,p.1+p.2]

theorem cyclic_inj : Injective (cyclic (X := X)) := by
  intro i j e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

private theorem cyclic_two {p q : X × X} {i j : Fin 3} (ne : i ≠ j)
    (h : cyclic p i = cyclic q i) (g : cyclic p j = cyclic q j) : p = q := by
  fin_cases i <;> fin_cases j <;> simp [cyclic] at ne h g <;> first
    | exact Prod.ext h g
    | exact Prod.ext g h
    | exact Prod.ext h (add_left_cancel ((congrArg (· + p.2) h.symm).trans g))
    | exact Prod.ext g (add_left_cancel ((congrArg (· + p.2) g.symm).trans h))
    | exact Prod.ext (add_right_cancel ((congrArg (p.1 + ·) h.symm).trans g)) h
    | exact Prod.ext (add_right_cancel ((congrArg (p.1 + ·) g.symm).trans h)) g

theorem cyclic_linear [Fintype X] {e g : Finset V} {x y : V}
    (he : e ∈ family f cyclic) (hg : g ∈ family f cyclic)
    (hx : x ∈ e) (hy : y ∈ e) (ux : x ∈ g) (uy : y ∈ g) (ne : x ≠ y) : e = g := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  obtain ⟨q,_,rfl⟩ := mem_image.mp hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have eq : p = q := cyclic_two (fun e => ne (by rw [e])) (edge_get.mp ux) (edge_get.mp uy)
  rw [eq]

end Examples
end
end Ulam
