import Conjectures.MubayiPolys

/-! With a common bound on the two child terms, the value is
bounded by an affine function of the product of the child masses. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

theorem A_le_g (t : ℝ) : A t ≤ g :=
  sub_le_self _ (by positivity)

theorem join_affine {d : ℝ} (sum : t+a+b=1)
    (hx : t*u*(1-u)+a*x ≤ t/4+a*d) (hy : t*v*(1-v)+b*y ≤ t/4+b*d) :
    joinVal t a b u v x y ≤
      t*(1-t)^2/4+d*(1-t)^3+a*b*(t/2-3*d*(1-t)) := by
  unfold joinVal
  rw [show 1-t = a+b by linarith]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg a),
    mul_le_mul_of_nonneg_left hy (sq_nonneg b)]

theorem split_upper (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : t+a+b=1)
    (hx : x ≤ g) (hy : y ≤ g) :
    joinVal t a b u v x y ≤ V t - (a-b)^2/4*(t/2-3*g*(1-t)) := by
  have one {z w c : ℝ} (hc : 0 ≤ c) (hw : w ≤ g) :
      t*z*(1-z)+c*w ≤ t/4+c*g := by
    linarith only [mul_nonneg ht (sq_nonneg (z-1/2)),mul_le_mul_of_nonneg_left hw hc]
  refine (join_affine sum (one ha hx) (one hb hy)).trans_eq ?_
  unfold V
  rw [show 1-t = a+b by linarith]
  ring

theorem join_test (ht' : t ≤ 1) (hx : 3/64 ≤ x) (hy : 3/64 ≤ y) :
    L t ≤ joinVal t ((1-t)/2) ((1-t)/2) (1/2) (1/2) x y := by
  have hn : 0 ≤ ((1-t)/2)^3 := pow_nonneg (by linarith) _
  unfold joinVal L
  linarith only [mul_le_mul_of_nonneg_left hx hn,mul_le_mul_of_nonneg_left hy hn]

theorem half_test (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3/64 ≤ joinVal (1/2) (1/4) (1/4) (1/2) (1/2) x y := by
  unfold joinVal
  linarith

theorem half_stop : 3/64 ≤ H (1/2) := by norm_num [H]

end
end LiuMubayiNonjump.Canopy
