import Conjectures.YanPengGapAverage
import Conjectures.YanPengSecondDefs

/-! At an optimum for the deletion, the full objective is bounded away
from zero. Its deficit pays for every two-coordinate averaging gain. -/

namespace YanPengSparsePerfection.Gap
open Finset

variable {r q : ℕ} {e : Finset (Fin q)} {x : Fin q → ℝ}

theorem full_half (hr : 2 ≤ r) (hq : r ≤ q)
    (big : (r:ℝ)*(r-1) + 2*(r.factorial:ℝ) ≤ q) :
    1/2 ≤ dval r q - (r.factorial:ℝ)/(q:ℝ)^r := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hp : 0 < (q:ℝ) := by linarith
  have hpow : (q:ℝ) ≤ (q:ℝ)^r := by
    simpa only [pow_one] using pow_le_pow_right₀ hq' (show 1 ≤ r by omega)
  have h₁ := one_sub_dval_le hq (by omega)
  have h₂ : (r.factorial:ℝ)/(q:ℝ)^r ≤ (r.factorial:ℝ)/(q:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hp hpow
  have h₃ : (r:ℝ)*(r-1)/2/q + (r.factorial:ℝ)/q ≤ 1/2 := by
    rw [← add_div,div_le_iff₀ hp]
    linarith
  linarith only [h₁,h₂,h₃]

theorem spread (hr : 2 ≤ r) (hq : r ≤ q)
    (big : (r:ℝ)*(r-1) + 2*(r.factorial:ℝ) ≤ q) (he : e.card = r)
    (hx : x ∈ simplex (Fin q)) (opt : lagrangian r (deleted r e) = lagPoly r (deleted r e) x)
    (i j : Fin q) : (x i - x j)^2 ≤ 32*((r.factorial:ℝ)/(q:ℝ)^r) := by
  have hp : 0 < q := by omega
  have cost : 0 ≤ (r.factorial:ℝ) * ∏ l ∈ e, x l :=
    mul_nonneg (by positivity) (prod_nonneg fun l _ => hx.1 l)
  have bound : dval r q - (r.factorial:ℝ)/(q:ℝ)^r ≤ lagPoly r (complete r q) x := by
    rw [← deleted_cost he,opt.symm]
    exact (deleted_lower he hp).trans (le_add_of_nonneg_right cost)
  have ge := (full_half hr hq big).trans bound
  have gain := average hr hp hx i j
  linarith only [bound,gain,mul_le_mul_of_nonneg_left ge (sq_nonneg (x i - x j))]

end YanPengSparsePerfection.Gap
