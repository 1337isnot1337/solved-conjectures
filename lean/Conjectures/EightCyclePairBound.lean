import Conjectures.EightCycleDot

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype K] [DecidableEq K] [Field F] [Fintype F]

def misses (A : Mat K F) (xy : (K → F) × (K → F)) := pairing A xy.1 xy.2 = 0

theorem pair_bound (A : Mat K F) (hA : A ≠ 0) :
    Fintype.card F * #(event (misses A)) ≤ 2 * (Fintype.card (K → F))^2 := by
  obtain ⟨j,hj⟩ : ∃ j, (fun i => A (i,j)) ≠ 0 := by
    by_contra! h
    exact hA (funext fun z => congrFun (h z.2) z.1)
  let P := fun x => dot (fun i => A (i,j)) x = 0
  let g := fun x i => dot (fun k => A (k,i)) x
  let n := Fintype.card (K → F)
  let p := Fintype.card F
  have hb (x : K → F) : p * #(event fun y => dot (g x) y = 0) ≤
      n + if P x then p*n else 0 := by
    split
    · exact le_add_left (Nat.mul_le_mul_left p (card_le_univ _))
    · rename_i hx
      rw [add_zero]
      exact dot_bound (fun he => hx (congrFun he j))
  change p * #(event fun e : (K → F) × (K → F) => dot (g e.1) e.2 = 0) ≤ 2*n^2
  rw [event_prod (fun x y => dot (g x) y = 0),mul_sum]
  apply (sum_le_sum (fun x _ => hb x)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul]
  have hs : p * #(event P) ≤ n := dot_bound hj
  change n*n + #(event P)*(p*n) ≤ 2*n^2
  rw [← mul_assoc,mul_comm _ p,two_mul,sq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n hs) _

end
end EightCycle.Shifts
