import Conjectures.GrinshpanCompare
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

def costs (a : Parameters) (r z v : ℕ → ℂ) (B : ℂ) (u : ℕ → ℂ) (j : ℕ) : Fin 4 → ℝ :=
  ![a.w j * deficit B, a.w (j+1) * residual B u (j+1),
    a.w j * penalty a r z v j / localWeight j,
    a.w (j+1) * penalty a r z v (j+1) / nextWeight j]

def coefs (a : Parameters) (p j : ℕ) : Fin 4 → ℝ :=
  ![lossWeight p j / a.w j,commonWeight p j / a.w (j+1),
    localWeight j * a.q j / a.w j,nextWeight j * (1 / a.q (j+1)) / a.w (j+1)]

theorem cost_sum (a : Parameters) (r z : ℕ → ℂ) (hv : v j = B*u j) :
    ∑ i, costs a r z v B u j i =
      income a r z v j - held a r z v B u j + held a r z v B u (j+1) := by
  rw [sum_cost a r z hv]
  simp [costs,Fin.sum_univ_succ]
  rw [held,show 1 - 1/localWeight (j+1) = 1/nextWeight j by linarith [share j]]
  ring

theorem coef_sum (hp : 3 ≤ p) (hw : Window p (j+1)) :
    multiplier (data hp) j * ∑ i, coefs (data hp) p j i ≤ 1 := by
  refine le_trans (le_of_eq ?_) (comparison hp hw).le
  apply congrArg (multiplier (data hp) j * ·)
  simp [coefs,Fin.sum_univ_succ]
  ring

theorem loss_pos (hp : 3 ≤ p) (j : ℕ) : 0 ≤ lossWeight p j := by
  have := tail_nn hp j
  have := source_pos hp
  unfold lossWeight
  positivity

theorem coef_pos (a : Parameters) (hp : 3 ≤ p) (j : ℕ) (i : Fin 4) :
    0 ≤ coefs a p j i := by
  have ht := loss_pos hp j
  have hc := common_nn hp j
  have hq : 0 ≤ a.q j := by
    cases j with
    | zero => exact a.q0.ge
    | succ j => exact (a.qp j).le
  have hn := a.qp j
  have hu := a.wp j
  have hv := a.wp (j+1)
  have hl := local_pos j
  have hr := next_pos j
  fin_cases i <;> simp [coefs] <;> positivity

end
end Grinshpan.Flow
