import Conjectures.UlamOddTail
import Conjectures.UlamOddBinomial

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem density (hn : 0 < n) (size : 2*(h+q) ≤ n) :
    2*m/((n-h).choose q:ℝ) ≤ (2*(loss q:ℝ))*m/n^q := by
  have l : (n:ℝ)^q ≤ (loss q:ℝ)*((n-h).choose q:ℝ) := by exact_mod_cast volume size
  have v : (0:ℝ) < (n-h).choose q := by exact_mod_cast Nat.choose_pos (by omega : q ≤ n-h)
  rw [div_le_div_iff₀ v (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m)]

def budget (d q : ℕ) : ℝ := 36*(factor d)^q*loss q

theorem budget_pos (d q : ℕ) : 0 < budget d q := by
  have z := loss_pos q
  unfold budget factor
  positivity

theorem mean_bound (hn : 0 < n) (size : 2*(h+q) ≤ n)
    {y : ℝ} (sm : (s:ℝ)^q ≤ (factor d)^q*y)
    (cost : y*m/n^q*exp z ≤ 6*twoRate d n m) :
    3*(s:ℝ)^q*(2*m/((n-h).choose q:ℝ))*exp z ≤ budget d q*twoRate d n m := by
  have a := mul_le_mul (mul_le_mul_of_nonneg_left sm (by norm_num : (0:ℝ) ≤ 3))
    (density (m := m) hn size) (by positivity)
    ((by positivity : (0:ℝ) ≤ 3*(s:ℝ)^q).trans
      (mul_le_mul_of_nonneg_left sm (by norm_num)))
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_
  have l : 0 ≤ (6:ℝ)*(factor d)^q*loss q := by unfold factor; positivity
  unfold budget
  simp only [div_eq_mul_inv] at cost ⊢
  linarith only [mul_le_mul_of_nonneg_left cost l]

end
end Ulam.Odd.Construction
