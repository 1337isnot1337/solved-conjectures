import Conjectures.ABSSProbLaw

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}

/-- Swapping all coordinates outside A splits the joint moment. -/
theorem law_separate (hs : ∀ z, ∑ s, p z s = 1) (A : Finset V)
    (f g : (V → S) → ℝ)
    (left : ∀ x y, (∀ z ∈ A, x z = y z) → f x = f y)
    (right : ∀ x y, (∀ z ∉ A, x z = y z) → g x = g y) :
    avg (law p) (fun ω => f ω * g ω) = avg (law p) f * avg (law p) g := by
  let swap (a : (V → S) × (V → S)) :=
    (fun i => if i ∈ A then a.1 i else a.2 i,fun i => if i ∈ A then a.2 i else a.1 i)
  have inv : Function.Involutive swap := fun a => by
    ext i <;> by_cases hi : i ∈ A <;> simp [swap,hi]
  let h (a : (V → S) × (V → S)) := (law p a.1 * f a.1) * (law p a.2 * g a.2)
  have eq (x y : V → S) : h (swap (x,y)) =
      law p x * (f x * g x) * law p y := by
    have l := left (swap (x,y)).1 x (fun z hz => by simp [swap,hz])
    have r := right (swap (x,y)).2 x (fun z hz => by simp [swap,hz])
    have w : law p (swap (x,y)).1 * law p (swap (x,y)).2 = law p x * law p y := by
      rw [law,law,law,law,← prod_mul_distrib,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [swap,hi,mul_comm]
    unfold h
    rw [l,r,mul_mul_mul_comm,w]
    ring
  have total := Equiv.sum_comp (inv.toPerm) h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ x, ∑ y, h (swap (x,y))) = ∑ x, ∑ y, h (x,y) at total
  simpa only [eq,h,avg,← mul_sum,← sum_mul,law_sum hs,mul_one] using total

theorem law_independent (hs : ∀ z, ∑ s, p z s = 1) (A : Finset V)
    (E F : (V → S) → Prop)
    (left : ∀ x y, (∀ z ∈ A, x z = y z) → (E x ↔ E y))
    (right : ∀ x y, (∀ z ∉ A, x z = y z) → (F x ↔ F y)) :
    chance (law p) (fun ω => E ω ∧ F ω) = chance (law p) E * chance (law p) F := by
  rw [chance_eq,chance_eq,chance_eq,← law_separate hs A _ _
    (fun x y h => by simp only [left x y h]) (fun x y h => by simp only [right x y h])]
  congr 1
  funext ω
  by_cases h : E ω <;> by_cases k : F ω <;> simp [h,k]

end
end ABSS
