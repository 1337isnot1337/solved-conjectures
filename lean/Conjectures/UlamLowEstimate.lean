import Conjectures.UlamLowCount
import Conjectures.UlamLowCosts
import Conjectures.PCFPickCard

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

theorem first (hn : 8 ≤ n) (hk : 0 < k) (S : Fin k → Side n) :
    (Fintype.card (Tuple S):ℝ) ≤
      avg (fun ω => scale n k * (winners S ω).card) := by
  let i : Fin k := ⟨0,hk⟩
  rw [avg_mul,show avg (fun ω => ((winners S ω).card:ℝ)) = _ from
    avg_filter univ (fun ω x => wins (S:=S) x ω),Finset.mul_sum]
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one] using
    sum_le_sum (s:=univ) fun x _ => win_prob hn i (S:=S) x

theorem charge_sum (c : Caps S u v w) (hn : 8 ≤ n) (i : Fin k) :
    ∑ x : Tuple S, ∑ y, Low.charge i x y ≤
      (Fintype.card (Tuple S):ℝ)^2 * (4^k*bill S u v w i) := by
  have _ := c.inhabited
  have m : (0:ℝ) < Fintype.card (Tuple S) := by positivity
  have bound (x : Tuple S) :
      ∑ y, Low.charge i x y ≤ (Fintype.card (Tuple S):ℝ)*(4^k*bill S u v w i) := by
    have a := avg_charge c hn i x
    rwa [avg_eq,inv_mul_le_iff₀ m] at a
  refine (sum_le_sum (fun x _ => bound x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← sq]

theorem second (c : Caps S u v w) (hn : 8 ≤ n) :
    avg (fun ω => scale n k ^ 2 * ∑ i, collisions (winners S ω) i) ≤
      (Fintype.card (Tuple S):ℝ)^2 * rate S u v w := by
  rw [avg_mul,avg_sum,rate,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => (avg_collisions S i).trans_le (charge_sum c hn i)

end
end Ulam.Low
