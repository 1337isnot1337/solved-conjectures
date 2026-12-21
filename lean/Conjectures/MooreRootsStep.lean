import Conjectures.MooreRootsTerms
import Mathlib.Tactic.LinearCombination

/-! The divided difference equals the derivative on the diagonal. Its
recurrence also gives an explicit derivative formula at every path root. -/

namespace MooreGap.Roots
open Real
noncomputable section

def slope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | n+2, x, y => p (n+1) y + x*slope (n+1) x y - slope n x y

theorem slope_step (n : ℕ) (x y : ℝ) :
    slope (n+2) x y = p (n+1) y + x*slope (n+1) x y - slope n x y := rfl

theorem delta (n : ℕ) (x y : ℝ) : p n x - p n y = (x-y)*slope n x y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [slope,p_zero]
  | one => simp [slope,p_one]
  | more n ih jh =>
    rw [p_step,p_step,slope_step]
    linear_combination x*jh - ih

theorem diagonal (n : ℕ) (x : ℝ) :
    (4-x^2)*slope (n+1) x x = 2*((n:ℝ)+2)*p n x - ((n:ℝ)+1)*x*p (n+1) x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [slope,p_zero,p_one]; ring
  | one => rw [slope_step,p_step,p_zero,p_one]; simp [slope]; ring
  | more n ih jh =>
    rw [slope_step (n+1),p_step (n+1),p_step n]
    rw [p_step n] at jh
    push_cast at jh ⊢
    linear_combination x*jh - ih

variable {k : ℕ}

theorem weight_cos (i : Fin k) :
    2*((k:ℝ)+1)*weight i = 4-alpha i^2 := by
  rw [weight,alpha]
  field_simp
  linarith [sin_sq_add_cos_sq (theta i)]

theorem derivative_weight (i : Fin k) :
    slope k (alpha i) (alpha i) * weight i = p (k-1) (alpha i) := by
  have hk : 1 ≤ k := by have := i.isLt; omega
  have d := diagonal (k-1) (alpha i)
  rw [Nat.sub_add_cancel hk,root,Nat.cast_sub hk,Nat.cast_one,← weight_cos] at d
  apply mul_left_cancel₀ (show (2:ℝ)*((k:ℝ)+1) ≠ 0 by positivity)
  linarith only [d]

theorem simple (i : Fin k) : slope k (alpha i) (alpha i) ≠ 0 := by
  intro eq
  exact prev_ne i (by rw [← derivative_weight,eq,zero_mul])

end
end MooreGap.Roots
