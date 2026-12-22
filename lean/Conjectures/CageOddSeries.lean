import Conjectures.CageOddEstimate

/-! The finite generating series has just two boundary terms. At a root,
both are controlled by the same last coordinate. -/

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

variable {s : ℕ} {b t x : ℝ}

def series (t x : ℝ) (s : ℕ) := ∑ j ∈ range s, p j x * t^j

theorem telescope (t x : ℝ) (n : ℕ) :
    (1-t*x+t^2)*series t x (n+1) = 1 - t^(n+1)*p (n+1) x + t^(n+2)*p n x := by
  induction n with
  | zero => simp [series,p_zero,p_one]
  | succ n ih =>
    have eq : series t x (n+2) = series t x (n+1) + p (n+1) x * t^(n+1) :=
      sum_range_succ _ _
    rw [eq,p_step,pow_succ t (n+2),pow_succ t (n+1)]
    rw [pow_succ t (n+1)] at ih
    linear_combination ih

theorem residual (hs : 0 < s) (hf : F b s x = 0) (e : 1-t*x+t^2 ≠ 0) :
    (1-t*x+t^2)*(series t x s - 1/(1-t*x+t^2)) =
      (b+t)*t^s*p (s-1) x := by
  have q := telescope t x (s-1)
  rw [show s-1+2 = s+1 by omega,Nat.sub_add_cancel hs,pow_succ] at q
  rw [mul_sub,mul_one_div,div_self e]
  unfold F at hf
  linear_combination q - t^s*hf

theorem denominator (hx : |x| ≤ 2) (ht : |t| ≤ 3/4) :
    1/16 ≤ 1-t*x+t^2 := by
  have le := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
  rw [← abs_mul] at le
  have lo := mul_nonneg (show 0 ≤ 3/4 - |t| by linarith)
    (show 0 ≤ 5/4 - |t| by linarith)
  linarith only [le,lo,le_abs_self (t*x),sq_abs t]

theorem last_bound (hs : 0 < s) (hb : 0 ≤ b) (h1 : b ≤ 3/4) (hx : |x| ≤ 2)
    (hf : F b s x = 0) : |p (s-1) x| ≤ 4 := by
  have d := denominator hx (t:=-b) (by rwa [abs_neg,abs_of_nonneg hb])
  have e : 1/16 ≤ 1+b^2+b*x := by linarith
  have h := mul_le_mul_of_nonneg_right e (sq_nonneg (p (s-1) x))
  rw [factor hs hf] at h
  nlinarith only [h,sq_abs (p (s-1) x)]

end
end MooreGap.Cage.Odd
