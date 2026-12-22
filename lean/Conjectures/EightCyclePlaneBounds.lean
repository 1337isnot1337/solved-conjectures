import Conjectures.EightCyclePlanePrecision
import Conjectures.EightCyclePlaneChoose
import Conjectures.EightCyclePlaneLogs

/-! Uniform coefficients in the two regimes, without changing the
prescribed upper bound C on the edge count. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {C α c : ℝ} {n m k j : ℕ}

theorem fixed_cap (pick : Chosen C α n k j) (ha : α ≤ 1/4) :
    (((2*3^j)^4 : ℕ):ℝ) ≤ (6*factor C)^4 := by
  have h := pick.fibers
  rw [gap,max_eq_left (by linarith : 4*α-1 ≤ 0),Real.rpow_zero,mul_one] at h
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

theorem growing_cap (hc : 0 < c) (hC : 0 < C) (ha : 1/4 < α) (ht : α < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m k j : ℕ}, Chosen C α n k j →
      c*n*(n:ℝ)^α ≤ m →
      ((32*3^j+16*(80*k)^2+(80*k)^4:ℕ):ℝ) ≤ K*(1+((m:ℝ)/n)^4/n) := by
  have gap' : 0 < gap α := lt_max_of_lt_right (by linarith)
  obtain ⟨L,hl,log⟩ := log_cost hC ht gap'
  have hf : 0 < factor C := zero_lt_one.trans_le (factor_ge C)
  refine ⟨(96*factor C+L)*(1/c^4),by positivity,?_⟩
  intro n m k j pick hm
  have log' := log pick.large pick.order
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le pick.large
  have p := precision hc ha hn hm
  push_cast
  refine le_trans (b := (96*factor C+L)*(n:ℝ)^gap α) ?_ ?_
  · linarith only [pick.fibers,log']
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine p.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end EightCycle.Plane
