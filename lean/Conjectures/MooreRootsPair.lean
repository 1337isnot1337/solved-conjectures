import Conjectures.MooreRootsShift

/-! Comparing two values in a single cluster. Its width scales with
the residual, even when the residual is much smaller than one. -/

namespace MooreGap.Roots
noncomputable section

variable {k : ℕ} {t x y r : ℝ} {i : Fin k}

theorem Near.rise (h : Near i t x) (g : Near i t y) (one : 1 ≤ t)
    (big : 2*(4*8^k+8^(k-1)) ≤ t) :
    t/2 ≤ |t*slope k x y + slope (k-1) x y| := by
  have pos := zero_lt_one.trans_le one
  have zz : |alpha i| ≤ 4 := (abs_alpha i).trans (by norm_num)
  have err : t * |slope k x y - slope k (alpha i) (alpha i)| ≤ 4*8^k := by
    have h₁ := slope_close (h.bound one) (g.bound one) zz k
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (h.diff pos) (g.diff pos))
      (show 0 ≤ (8:ℝ)^k by positivity)
    apply (mul_le_mul_of_nonneg_left (h₁.trans h₂) pos.le).trans_eq
    field_simp
    ring
  have tri := abs_add_le (slope k x y) (-(slope k x y - slope k (alpha i) (alpha i)))
  rw [abs_neg,neg_sub,add_sub_cancel] at tri
  have low := mul_le_mul_of_nonneg_left ((simple_bound i).trans tri) pos.le
  have base := abs_add_le (t*slope k x y + slope (k-1) x y) (-slope (k-1) x y)
  rw [add_neg_cancel_right,abs_mul,abs_of_pos pos,abs_neg] at base
  linarith only [base,slope_bound (h.bound one) (g.bound one) (k-1),low,err,big]

theorem Near.pair (h : Near i t x) (g : Near i t y) (one : 1 ≤ t)
    (big : 2*(4*8^k+8^(k-1)) ≤ t)
    (hx : |value k t x| ≤ r) (hy : |value k t y| ≤ r) : |t*(x-y)| ≤ 4*r := by
  have eq : value k t x - value k t y = (x-y)*(t*slope k x y+slope (k-1) x y) := by
    rw [value,value]
    linear_combination t*delta k x y + delta (k-1) x y
  have upper := (abs_sub (value k t x) (value k t y)).trans (add_le_add hx hy)
  rw [eq,abs_mul] at upper
  have lower := mul_le_mul_of_nonneg_left (h.rise g one big) (abs_nonneg (x-y))
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le one)]
  linarith only [lower,upper]

end
end MooreGap.Roots
