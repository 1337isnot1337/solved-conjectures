import Conjectures.TripleOverlapCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Pass from the squared overlap bound to the row sum for a real degree cap. -/

namespace PackingBoundedCodegree
open Finset
open scoped Classical
noncomputable section

open Real

theorem overlap_mean {V : Type} (X : Finset V) (a : V → ℝ)
    {d q : ℝ} (dp : 0 < d) (bound : (X.card:ℝ) ≤ d) (cap : q^2 ≤ d)
    (quad : ∑ i ∈ X, (a i)^2 ≤ q*(X.card:ℝ)^2) :
    ∑ i ∈ X, a i ≤ d^(1.75:ℝ) := by
  let u := d^(0.75:ℝ)
  have up : 0 < u := by unfold u; positivity
  have eq : d^(1.75:ℝ) = u*d := by
    rw [show (1.75:ℝ) = 0.75+1 by norm_num,rpow_add dp,rpow_one]
  have sqr : u^2 = d^(0.5:ℝ)*d := by
    rw [← rpow_natCast]
    unfold u
    rw [← rpow_mul dp.le,show (0.75:ℝ)*(2:ℕ) = 0.5+1 by norm_num,rpow_add dp,rpow_one]
  have small : q ≤ d^(0.5:ℝ) := by
    rw [show (0.5:ℝ) = 1/2 by norm_num,← sqrt_eq_rpow]
    nlinarith only [cap,sq_sqrt dp.le,sqrt_nonneg d]
  have first : ∑ i ∈ X, (a i)^2 ≤ u^2*d := by
    apply quad.trans
    rw [sqr,mul_assoc,← sq]
    gcongr
  have second : 2*u*(∑ i ∈ X, a i) ≤ (∑ i ∈ X, (a i)^2) + X.card*u^2 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (u-a i)]
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  linarith only [first,second,mul_le_mul_of_nonneg_right bound (sq_nonneg u)]

end
end PackingBoundedCodegree
