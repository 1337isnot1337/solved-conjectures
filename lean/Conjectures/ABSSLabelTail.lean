import Conjectures.ABSSLabelMean

/-! Exponential Markov inequality for the combined normalized score. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

theorem level_risk (budget : Budget B d Q p K b C) :
    Real.exp (-level b C K) ≤ risk b C K := by
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one budget.c1
  have kp : 0 < K := lt_of_lt_of_le zero_lt_one budget.k1
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff,level]
  apply div_le_div_of_nonneg_left budget.pb.le (by positivity)
  have k2 : 1 ≤ K^2 := one_le_pow₀ budget.k1
  have c := mul_le_mul_of_nonneg_left k2 (show 0 ≤ C*K^2 by positivity)
  linarith [show 0 ≤ C*K^4 by positivity]

theorem overflow (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V) :
    chance (law π) (fun ω => 2*level b C K < total S g b z ω) ≤ risk b C K := by
  refine le_trans ?_ (level_risk budget)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*level b C K))
  rw [← avg_indicator,← Real.exp_add,show 2*level b C K + -level b C K = level b C K by ring]
  refine le_trans ?_ (joint_bound ready r budget draw z)
  apply avg_mono (law_nonneg (fun A => (draw A).nn))
  intro ω
  split
  · next h => exact Real.exp_le_exp.mpr h.le
  exact (Real.exp_pos _).le

end
end ABSS.Label
