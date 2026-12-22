import Conjectures.EightCycleBoundaryTail

namespace EightCycle.Boundary.Random
open Finset PCF Real
open scoped Classical
noncomputable section

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [Nonempty X]

theorem one_sample (E : X → Prop) [DecidablePred E] :
    avg (fun x => exp (if E x then -1 else 0)) ≤ exp (-(3/5)*prob E) := by
  have he (x) : exp (if E x then -1 else 0) =
      ((exp (-1) - 1) * (if E x then 1 else 0) + 1) := by
    by_cases hx : E x <;> simp [hx]
  have eq : avg (fun x => if E x then 1 else 0) = prob E := by
    unfold prob
    congr 1
    funext x
    by_cases hx : E x <;> simp [hx]
  simp only [he,avg_add,avg_mul,eq,avg_const]
  have hl : exp (-1) ≤ 2/5 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (show exp (-1) - 1 ≤ -(3/5) by linarith) (prob_nonneg E)) le_rfl)
    (add_one_le_exp _)

theorem lower (E : X → Prop) [DecidablePred E]
    {m : ℕ} (eq : (Fintype.card A:ℝ) * prob E = m) (hm : 400 ≤ m) :
    prob (fun w : A → X => 2*(univ.filter fun i => E (w i)).card < m) ≤ 1/32 := by
  let f (w : A → X) := exp (-(((univ.filter fun i => E (w i)).card):ℝ))
  let g (_ : A) (x : X) := exp (if E x then -1 else 0)
  have he (w : A → X) : f w = ∏ i, g i (w i) := by
    unfold f g
    rw [← exp_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one]
  have avg_le : avg f ≤ exp (-(3/5)*m) := by
    rw [show f = _ from funext he,avg_coords univ g]
    refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (uni_nonneg _) (exp_pos _).le) (fun _ _ => one_sample E)).trans ?_
    rw [prod_const,← exp_nat_mul,card_univ,← eq,mul_left_comm]
  apply le_of_mul_le_mul_left _ (exp_pos (-(m:ℝ)/2))
  refine le_trans (prob_markov f (fun _ => (exp_pos _).le) _ ?_) (avg_le.trans ?_)
  · intro w hw
    have hc : 2*((univ.filter fun i => E (w i)).card:ℝ) < m := by exact_mod_cast hw
    exact exp_le_exp.mpr (by linarith)
  · rw [← div_le_iff₀' (exp_pos _),← exp_sub,show -(3/5)*(m:ℝ) - -(m:ℝ)/2 =
        -((m:ℝ)/10) by ring,exp_neg,inv_eq_one_div]
    have h : (400:ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((m:ℝ)/10)])

end
end EightCycle.Boundary.Random
