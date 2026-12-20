import Conjectures.ABSSRejectCoins

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

theorem avg_comm {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) (F : X → Y → ℝ) :
    avg p (fun x => avg q (F x)) = avg q (fun y => avg p (fun x => F x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}

def mix (r : V → Bool) (x y : V → S) (z : V) := if r z then x z else y z

theorem swap (p : V → S → ℝ) (r : V → Bool) (F : (V → S) → (V → S) → ℝ) :
    avg (law p) (fun x => avg (law p) (fun y => F (mix r x y) (mix r y x))) =
      avg (law p) (fun x => avg (law p) (F x)) := by
  let switch (w : (V → S) × (V → S)) := (mix r w.1 w.2,mix r w.2 w.1)
  have inv : Function.Involutive switch := fun w => by
    ext z <;> cases hr : r z <;> simp [switch,mix,hr]
  have weight (x y : V → S) :
      law p (mix r x y) * law p (mix r y x) = law p x * law p y := by
    rw [law,law,law,law,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun z _ => by cases hr : r z <;> simp [mix,hr,mul_comm]
  let g (w : (V → S) × (V → S)) := law p w.1 * law p w.2 * F w.1 w.2
  have total := Equiv.sum_comp (inv.toPerm) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ x, ∑ y, g (switch (x,y))) = ∑ x, ∑ y, g (x,y) at total
  simpa only [g,switch,weight,avg,mul_sum,← mul_assoc] using total

end
end ABSS.Reject
