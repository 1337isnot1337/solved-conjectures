import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! Moore bounds and the matrix walk polynomials for radius k. -/

namespace MooreGap.Walk
open Finset
noncomputable section

def M (d k : ℕ) : ℕ := 1 + d * ∑ j ∈ range k, (d-1)^j

variable {V : Type} [Fintype V] [DecidableEq V]

def P (z : ℝ) (A : Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | 1 => A
  | n+2 => A * P z A (n+1) - z • P z A n

theorem P_zero (z : ℝ) (A : Matrix V V ℝ) : P z A 0 = 1 := rfl

theorem P_one (z : ℝ) (A : Matrix V V ℝ) : P z A 1 = A := rfl

theorem P_step (z : ℝ) (A : Matrix V V ℝ) (n : ℕ) :
    P z A (n+2) = A * P z A (n+1) - z • P z A n := rfl

end
end MooreGap.Walk
