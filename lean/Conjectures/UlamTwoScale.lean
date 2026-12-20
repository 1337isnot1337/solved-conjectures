import Conjectures.UlamPotential

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

def twoRoot (n : ℝ) := (n * log n)^(1/3:ℝ)

theorem two_cube {x : ℝ} (hx : 1 ≤ x) : twoRoot x ^ 3 = x * log x := by
  have h : 0 ≤ x * log x := mul_nonneg (by linarith) (log_nonneg hx)
  rw [twoRoot,← rpow_mul_natCast h]
  norm_num

theorem two_rate {x : ℝ} (hx : 1 < x) : rate 2 x * log x = x * twoRoot x := by
  have h : 0 < x := by linarith
  have l := log_pos hx
  simp only [rate,↓reduceIte,twoRoot,mul_rpow h.le l.le]
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  rw [show x^(4/3:ℝ) = x * x^(1/3:ℝ) by
    conv_rhs => lhs; rw [← rpow_one x]
    rw [← rpow_add h]
    norm_num]
  have e : log x ^ (1/3:ℝ) * log x ^ (2/3:ℝ) = log x := by
    rw [← rpow_add l]
    norm_num
  linarith only [congrArg (fun z => (x*x^(1/3:ℝ))*z) e]

theorem logarithm_sq :
    ∀ᶠ n : ℕ in atTop, 4096 * (log n)^2 ≤ (n:ℝ) := by
  have t := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ) < 1/4096 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually t] with n h
  have h' : (log n)^2 ≤ (1/4096:ℝ)*n := by
    simpa only [rpow_two,rpow_one,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] using h
  linarith only [h']

theorem two_parameters :
    ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ 1 ≤ log n ∧ 2 ≤ twoRoot n ∧ 16 * (twoRoot n)^2 ≤ n := by
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8,t.eventually (eventually_ge_atTop 1),
    logarithm_sq] with n hn hl h
  have x : (8:ℝ) ≤ n := by exact_mod_cast hn
  have cube := two_cube (show (1:ℝ) ≤ n by linarith)
  have a : 2 ≤ twoRoot n := by
    by_contra! r
    have r0 : 0 ≤ twoRoot n := by
      have u : 0 ≤ log n := by linarith
      unfold twoRoot
      positivity
    have b := pow_lt_pow_left₀ r r0 (show 3 ≠ 0 by omega)
    linarith only [b,cube,x, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  refine ⟨hn,hl,a,?_⟩
  by_contra! r
  have b := pow_lt_pow_left₀ r (Nat.cast_nonneg n) (show 3 ≠ 0 by omega)
  have c : (16 * twoRoot n ^ 2)^3 = 4096 * (n:ℝ)^2 * (log n)^2 := by
    rw [mul_pow,pow_right_comm,cube]
    ring
  linarith only [c,b,mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))]

end Examples
end
end Ulam
