import Conjectures.GrinshpanShares

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

theorem cost_pos (a : Parameters) (r z v : ℕ → ℂ) (hb : ‖B‖ ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ 1) (j : ℕ) (i : Fin 4) : 0 ≤ costs a r z v B u j i := by
  have h0 : 0 ≤ deficit B := by unfold deficit; nlinarith [norm_nonneg B]
  have h1 := rem_nn (hu (j+1)) B
  have h2 := penalty_nn a r z v j
  have h3 := penalty_nn a r z v (j+1)
  have hu := a.wp j
  have hv := a.wp (j+1)
  have hl := local_pos j
  have hr := next_pos j
  fin_cases i <;> simp [costs] <;> positivity

theorem held_le (a : Parameters) (r z : ℕ → ℂ) (hv : v j = B*u j)
    (hb : ‖B‖ ≤ 1) (hu : ‖u j‖ ≤ 1) :
    0 ≤ held a r z v B u j ∧ held a r z v B u j ≤ income a r z v j := by
  have h0 : 0 ≤ deficit B := by unfold deficit; nlinarith [norm_nonneg B]
  have h1 := rem_nn hu B
  have h2 := penalty_nn a r z v j
  have hw := a.wp j
  have hl := local_pos j
  have ht : 0 ≤ 1 - 1 / localWeight j := by
    unfold localWeight Scalar.left
    split <;> norm_num
  constructor
  · unfold held
    positivity
  rw [← sub_nonneg,sum_cost a r z hv]
  positivity

def terms (a : Parameters) (r z v : ℕ → ℂ) (x y : ℝ) (j : ℕ) : Fin 4 → ℝ :=
  ![x,y,‖err r z v j‖,‖err r z v (j+1)‖ / a.q (j+1)]

theorem pair_costs (hr : Recurs a r z v l) {x y : ℝ}
    (hx : x^2 ≤ lossWeight p j * deficit B)
    (hy : y^2 ≤ commonWeight p j * residual B u (j+1)) (i : Fin 4) :
    terms a r z v x y j i ^ 2 ≤ coefs a p j i * costs a r z v B u j i := by
  have hl := local_pos j
  have hn := next_pos j
  have hw := a.wp j
  have ht := a.wp (j+1)
  have hq := a.qp j
  fin_cases i <;> simp [terms,coefs,costs,penalty]
  · field_simp
    exact hx
  · field_simp
    exact hy
  · cases j with
    | zero => simp [err,hr.2.1]
    | succ j =>
      have := a.qp j
      field_simp
      exact le_rfl
  field_simp
  exact le_rfl

end
end Grinshpan.Flow
