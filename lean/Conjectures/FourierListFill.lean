import Conjectures.FourierListBasic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace FourierDim
open Finset
noncomputable section

variable {Y : Type} [Fintype Y] {q : ℕ}

theorem Hidden.sum_coord (i : Fin q) (Q : Y → ℝ) :
    (Fintype.card Y : ℝ) * ∑ w : Fin q → Y, Q (w i) =
    (Fintype.card (Fin q → Y) : ℝ) * ∑ y, Q y := by
  let switch : (Fin q → Y) × Y → (Fin q → Y) × Y :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive switch := fun z => by simp [switch]
  let g (z : (Fin q → Y) × Y) := Q z.2
  have total := Equiv.sum_comp inv.toPerm g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ w, ∑ y, g (switch (w,y))) = ∑ w, ∑ y, g (w,y) at total
  simpa only [g,switch,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using total

variable [DecidableEq Y]

theorem Hidden.fill_sum (i : Fin q) (y : Y) (f : (Fin q → Y) → ℝ) :
    ∑ w, f (Function.update w i y) =
    ∑ w, if w i = y then (Fintype.card Y : ℝ) * f w else 0 := by
  let switch : (Fin q → Y) × Y → (Fin q → Y) × Y :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive switch := fun z => by simp [switch]
  let g (z : (Fin q → Y) × Y) := if z.1 i = y then f z.1 else 0
  have total := Equiv.sum_comp inv.toPerm g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ w, ∑ x, g (switch (w,x))) = ∑ w, ∑ x, g (w,x) at total
  simpa [g,switch,mul_ite] using total

theorem K_apply (q : ℕ) (y : Y) (f : (Fin q → Y) → ℝ) :
    ∑ w, K q y w * f w =
    ((Fintype.card (Fin q → Y) : ℝ)*q)⁻¹ * ∑ i, ∑ w, f (Function.update w i y) := by
  simp only [K,sum_mul,Hidden.fill_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  split <;> ring

end
end FourierDim
