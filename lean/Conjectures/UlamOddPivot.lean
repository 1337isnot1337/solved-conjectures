import Conjectures.UlamOddRate

/-! The transition scale is the positive root of x^(2d+1) = n log n. The corresponding edge count is the center for the partition potential. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

def root (d n : ℕ) := ((n:ℝ)*log n)^(1/(arity d:ℝ))

def pivot (d n : ℕ) := (n:ℝ)^d * root d n^(d+1)

variable {n : ℕ}

theorem root_pos (hn : 1 < (n:ℝ)) (d : ℕ) : 0 < root d n := by
  have hl := log_pos hn
  unfold root
  have nn : 0 < (n:ℝ) := by linarith
  positivity

theorem root_pow (hn : 1 < (n:ℝ)) (d : ℕ) : root d n^(arity d) = n*log n := by
  have hl := log_pos hn
  have pr : 0 < (arity d:ℝ) := by unfold arity; positivity
  rw [root,← rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ pr.ne',rpow_one]

theorem rate_mul (hn : 1 < (n:ℝ)) (d : ℕ) :
    rate d n * log n = (n:ℝ)^d * root d n^d := by
  have hl := log_pos hn
  have nn : 0 < (n:ℝ) := by linarith
  have pr : 0 < (arity d:ℝ) := by unfold arity; positivity
  have add : ((d:ℝ)+1)/(arity d:ℝ) + d/(arity d:ℝ) = 1 := by
    rw [← add_div, div_eq_iff pr.ne']
    unfold arity
    push_cast
    ring
  have factor : (log n)^(((d:ℝ)+1)/(arity d:ℝ)) * (log n)^((d:ℝ)/(arity d:ℝ)) =
      log n := by rw [← rpow_add hl, add, rpow_one]
  rw [rate, root, ← rpow_mul_natCast (by positivity), one_div, inv_mul_eq_div,
    mul_rpow nn.le hl.le, rpow_add nn, rpow_natCast, div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  linarith only [congrArg (fun z : ℝ => (n:ℝ)^d * (n:ℝ)^((d:ℝ)/(arity d:ℝ)) * z) factor]

theorem pivot_rate (hn : 1 < (n:ℝ)) (d : ℕ) :
    pivot d n = root d n * log n * rate d n := by
  rw [pivot, mul_assoc, mul_comm (log n), rate_mul hn, pow_succ]
  ring

theorem amounts (hn : 1 < (n:ℝ)) (d : ℕ) : 0 < pivot d n ∧ 0 < rate d n := by
  have nn : 0 < (n:ℝ) := by linarith
  have h := root_pos hn d
  have hl := log_pos hn
  constructor
  · unfold pivot
    positivity
  unfold rate
  positivity

end
end Ulam.Odd
