import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar recurrence for nonbacktracking walks and the limiting path spectrum. -/

namespace MooreGap.Roots
open Real
noncomputable section

def P (z : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x * P z (n+1) x - z * P z n x

def p := P 1

def F (z : ℝ) (k : ℕ) (x : ℝ) := P z k x + P z (k-1) x

theorem P_zero (z x : ℝ) : P z 0 x = 1 := rfl
theorem P_one (z x : ℝ) : P z 1 x = x := rfl
theorem P_step (z : ℝ) (n : ℕ) (x : ℝ) :
    P z (n+2) x = x * P z (n+1) x - z * P z n x := rfl

theorem p_zero (x : ℝ) : p 0 x = 1 := rfl
theorem p_one (x : ℝ) : p 1 x = x := rfl
theorem p_step (n : ℕ) (x : ℝ) : p (n+2) x = x * p (n+1) x - p n x := by
  rw [p,P_step,one_mul]

variable {k : ℕ}

def theta (i : Fin k) := ((i.val:ℝ) + 1)*π/((k:ℝ)+1)
def alpha (i : Fin k) := 2*cos (theta i)
def weight (i : Fin k) := 2/((k:ℝ)+1)*sin (theta i)^2

end
end MooreGap.Roots
