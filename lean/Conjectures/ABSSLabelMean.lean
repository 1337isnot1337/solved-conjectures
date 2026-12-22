import Conjectures.ABSSLabelBound
import Conjectures.ABSSLabelRandom

/-! The total number of sampled positions is small enough for the desired exponential estimate. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

theorem joint_bound (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V) :
    avg (law π) (fun ω => Real.exp (total S g b z ω)) ≤ Real.exp (level b C K) := by
  simp_rw [total_eq]
  refine (joint (fun i => (draw i).nn) (fun i => (draw i).one)
    (G.g z) (term S g b z) (fun i => 4*(4*Q/B)*(T S g z i).card)
    (home ready r budget draw z) (fun f hf A _ => outside ready r budget draw z f hf A)).trans ?_
  rw [Real.exp_le_exp,← mul_sum,T_size]
  have q0 := ready.sh.q0
  have bp := budget.pB
  refine (mul_le_mul_of_nonneg_left (count ready r budget z) (by positivity)).trans ?_
  exact (show 4*(4*Q/B)*(8*b^2*p*d) = 128*b^2*p*d*Q/B by ring).trans_le budget.mean

end
end ABSS.Label
