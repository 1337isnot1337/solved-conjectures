import Conjectures.UlamLowBill

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n}

def mark (i : Fin k) (ω : Alignment n k) (a : Fin n) (x : Tuple S) :=
  if (x i).val 1 = a then bonus (wins x ω) else 0

theorem degree_mark (i : Fin k) (ω : Alignment n k) (a : Fin n) :
    degree (winners S ω) i a = ∑ x : Tuple S, mark i ω a x := by
  rw [degree,winners,card_filter,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : wins x ω <;> by_cases e : (x i).val 1 = a <;> simp [h,e,mark,bonus]

theorem mark_sum (i : Fin k) (ω : Alignment n k) (x y : Tuple S) :
    ∑ a, mark i ω a x * mark i ω a y =
      if same i x y then bonus (wins x ω ∧ wins y ω) else 0 := by
  rw [sum_eq_single_of_mem ((x i).val 1) (mem_univ _)]
  · by_cases h : same i x y
    · rw [ite_eq_left h]
      by_cases a : wins x ω <;> by_cases b : wins y ω <;>
        simp [mark,bonus,a,b,show (y i).val 1 = (x i).val 1 from h]
    simp [mark,same] at h ⊢
    simp [h]
  intro a _ ne
  simp [mark,Ne.symm ne]

theorem collisions_eq (i : Fin k) (ω : Alignment n k) :
    collisions (winners S ω) i =
      ∑ x : Tuple S, ∑ y, if same i x y then bonus (wins x ω ∧ wins y ω) else 0 := by
  simp only [collisions,degree_mark,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => Eq.trans
    (sum_congr rfl fun _ _ => mul_comm _ _) (mark_sum i ω x y)

theorem avg_collisions (S : Fin k → Side n) (i : Fin k) :
    scale n k ^ 2 * avg (fun ω => collisions (winners S ω) i) =
      ∑ x : Tuple S, ∑ y, Low.charge i x y := by
  simp only [collisions_eq,avg_sum,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : same i x y
  · simp only [Low.charge,ite_eq_left h]
    rfl
  simp [Low.charge,h,avg_const]

end
end Ulam.Low
