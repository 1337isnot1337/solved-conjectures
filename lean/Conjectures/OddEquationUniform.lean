import Conjectures.OddEquationVolume
import Conjectures.OddEquationError
import Mathlib.Algebra.BigOperators.Field

namespace OddEquation
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {a : I → ℤ}
  {M : ℤ} (p : ∀ i, Step (a i) M) {d : ℕ}

theorem uniform_lead (hM : 0 < M) (hd : Fintype.card I = d+1) (hd' : 0 < d)
    {z : J → ℝ} (hz : InUnit z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : J → ℝ), (∑ u, w u) = 0 → (∀ u, |w u| ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → Err n C (count a (eval z w n) / (n:ℝ)^d)
        (factor p d * volume a d z w) := by
  classical
  choose c hc hb using fun u : I → J =>
    ((locations_lead p hM hd' hz u).smul (signProduct a)).normalized
  refine ⟨∑ u, c u,sum_nonneg fun u _ => hc u,fun w hw bound n hn => ?_⟩
  rw [transform p hM hd hz hw,volume,mul_sum,sum_div]
  apply Err.sum
  intro u
  rw [mul_left_comm (factor p d),mul_left_comm (factor p d),mul_div_assoc]
  apply (hb u n hn).unit
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => bound _)

end
end OddEquation
