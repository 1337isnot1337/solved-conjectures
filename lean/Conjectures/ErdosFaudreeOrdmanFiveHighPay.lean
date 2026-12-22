import Conjectures.ErdosFaudreeOrdmanFiveHighRatio

/-! Convert the paid integer amounts at one leaf to the continuous
geometric-mean inequalities. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Grid
noncomputable section

variable {x y p : ℝ} {l r paid : ℕ}

theorem root_pair (xn : 0 ≤ x) (yn : 0 ≤ y)
    (a : (Q:ℝ)*x ≤ l) (b : (Q:ℝ)*y ≤ r)
    (square : l*r ≤ paid^2) (bound : (paid:ℝ) ≤ Q*p) :
    Real.sqrt x * Real.sqrt y ≤ p := by
  have qp := q_pos
  apply le_of_mul_le_mul_left _ qp
  refine le_trans ?_ bound
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt xn,Real.sq_sqrt yn]
  have he : (l:ℝ)*r ≤ (paid:ℝ)^2 := by exact_mod_cast square
  linarith only [he,mul_le_mul a b (by positivity) (by positivity)]

theorem price_bound (cost : ℕ) (ls : (l:ℝ) ≤ Q*x) (lt : (r:ℝ) ≤ Q*y) :
    ((cost*(l+r)/2000:ℕ):ℝ) ≤ (Q:ℝ)*((cost:ℝ)/1000*((x+y)/2)) := by
  have h := cast_div_le (cost*(l+r)) 2000
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_left (add_le_add ls lt)
    (show (0:ℝ) ≤ cost by positivity)]

theorem bonus_bound (error : ℕ) {root : ℕ} (xn : 0 ≤ x) (yn : 0 ≤ y)
    (a : (l:ℝ) ≤ Q*x) (b : (r:ℝ) ≤ Q*y) (sq : root^2 ≤ l*r) :
    ((error*root/1000:ℕ):ℝ) ≤
      (Q:ℝ)*((error:ℝ)/1000*(Real.sqrt x * Real.sqrt y)) := by
  have qp := q_pos
  have rt : (root:ℝ) ≤ Q*(Real.sqrt x * Real.sqrt y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt xn,Real.sq_sqrt yn]
    have h : (root:ℝ)^2 ≤ (l:ℝ)*r := by exact_mod_cast sq
    linarith only [h,mul_le_mul a b (by positivity) (by positivity)]
  have h := cast_div_le (error*root) 1000
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_left rt (show (0:ℝ) ≤ error by positivity)]

end
end ErdosFaudreeOrdmanRectangle.Five.High
