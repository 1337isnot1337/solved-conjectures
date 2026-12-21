import Conjectures.MooreRootsOrder

/-! The path recurrence in trigonometric coordinates. -/

namespace MooreGap.Roots
open Real
noncomputable section

theorem scale (t x : ℝ) (n : ℕ) : P (t^2) n (t*x) = t^n * p n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P_zero,p_zero]
  | one => simp [P_one,p_one]
  | more n ih jh =>
    rw [P_step,jh,ih,p_step,pow_succ,pow_succ]
    ring

theorem triple_sine (t u : ℝ) :
    sin (u+t) = 2*cos t * sin u - sin (u-t) := by
  rw [sin_add,sin_sub]
  ring

theorem p_trig (n : ℕ) (t : ℝ) : p n (2*cos t) * sin t = sin (((n:ℝ)+1)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p_zero]
  | one => rw [p_one,Nat.cast_one,add_mul,one_mul,sin_add]; ring
  | more n ih jh =>
    rw [p_step,sub_mul,mul_assoc,jh,ih]
    push_cast
    rw [show ((n:ℝ)+2+1)*t = ((n:ℝ)+1+1)*t+t by ring,triple_sine,
      show ((n:ℝ)+1+1)*t-t = ((n:ℝ)+1)*t by ring]

variable {k : ℕ}

theorem theta_multiple (i : Fin k) : ((k:ℝ)+1)*theta i = ((i.val+1:ℕ):ℝ)*π := by
  rw [theta,mul_div_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]

theorem root (i : Fin k) : p k (alpha i) = 0 := by
  apply (mul_eq_zero.mp (show p k (alpha i) * sin (theta i) = 0 by
    rw [alpha,p_trig,theta_multiple,sin_nat_mul_pi])).resolve_right
  exact (sine_pos i).ne'

theorem prev (i : Fin k) : p (k-1) (alpha i) = -((-1:ℝ)^(i.val+1)) := by
  apply mul_right_cancel₀ (sine_pos i).ne'
  have h : 1 ≤ k := by have := i.isLt; omega
  rw [alpha,p_trig,Nat.cast_sub h,Nat.cast_one,
    show ((k:ℝ)-1+1)*theta i = ((k:ℝ)+1)*theta i - theta i by ring,
    theta_multiple,sin_nat_mul_pi_sub,neg_mul]

theorem prev_sq (i : Fin k) : p (k-1) (alpha i)^2 = 1 := by
  rw [prev,neg_sq,← pow_mul,mul_comm _ 2,pow_mul]
  norm_num

theorem prev_ne (i : Fin k) : p (k-1) (alpha i) ≠ 0 := by
  rw [prev]
  exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))

end
end MooreGap.Roots
