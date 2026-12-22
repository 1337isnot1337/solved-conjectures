import Conjectures.EightCycleBoundaryZero
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open Filter Real

theorem beats_choices (C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((t:ℝ)^192)^t * ((t:ℝ)^192)^t *
      exp (-room C D * (t:ℝ)^2) ≤ 1/32 := by
  let q := room C D
  have h : 0 < q := exp_pos _
  have l := isLittleO_log_id_atTop.bound (show 0 < q/768 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (64/q)),
    eventually_ge_atTop 1] with t ht high big
  have pt : (1:ℝ) ≤ t := by exact_mod_cast big
  have p : (0:ℝ) < t := by linarith
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_pos p] at ht
  have logb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) p.le
  have x : 64 ≤ (t:ℝ)*q := (div_le_iff₀ h).mp high
  have y := mul_le_mul_of_nonneg_right pt (by positivity : 0 ≤ (t:ℝ)*q)
  have e : exp (-32) ≤ 1/32 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 32])
  have base : (t:ℝ)^192 = exp (192 * log t) := by
    rw [← exp_log p] at ⊢
    rw [log_exp]
    simpa using (exp_nat_mul (log t) 192).symm
  refine le_trans ?_ e
  rw [base,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  change _ + -q * (t:ℝ)^2 ≤ _
  linarith only [x,y,logb]

end
end EightCycle.Boundary
