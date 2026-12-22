import Conjectures.MoorePriceBasic

/-! Above the middle range, the logarithm is controlled by the
quadratic weight. Any shortfall in x² below 2r² costs cubic error. -/

namespace MooreGap.Price
open Real Roots

variable {x r : ℝ}

theorem outer_log (hr : 20 ≤ r) (hx : r ≤ |x|) (ne : 2*x+1 ≠ 0) :
    log |2*x+1| ≤ log r + 2*(x^2/r^2) := by
  have rp : 0 < r := by linarith
  have xp := abs_pos.mpr ne
  have t := log_le_sub_one_of_pos (div_pos xp rp)
  rw [log_div xp.ne' rp.ne'] at t
  have l : |2*x+1|/r ≤ 2*(x^2/r^2) + 1 := by
    have le := abs_add_le (2*x) 1
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at le
    have b := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
    rw [← sq,sq_abs] at b
    field_simp
    linarith only [b,mul_le_mul_of_nonneg_right le rp.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ r by linarith) rp.le]
  linarith only [l,t]

theorem deficit (hr : 20 ≤ r) (hx : r ≤ |x|) (lt : x^2 ≤ 2*r^2) :
    r*(2*r^2-x^2) ≤ |F (r^2) 3 x| + r^2 := by
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ r) hx 2
  rw [sq_abs] at sq
  have t := abs_sub (F (r^2) 3 x) (x^2-r^2)
  rw [show F (r^2) 3 x - (x^2-r^2) = x*(x^2-2*r^2) by rw [cubic,add_sub_cancel_right],
    abs_mul,abs_of_nonpos (sub_nonpos.mpr lt),abs_of_nonneg (sub_nonneg.mpr sq)] at t
  linarith only [t,lt,mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr lt)]

theorem correction (hr : 20 ≤ r) (hx : r ≤ |x|) :
    (2-x^2/r^2)*(L r-2) ≤ 1 + |F (r^2) 3 x|/r := by
  have rp : 0 < r := by linarith
  rcases le_total (x^2/r^2) 2 with lt|gt
  · refine (mul_le_mul_of_nonneg_left (show L r - 2 ≤ r by linarith [(L_bounds hr).2])
      (sub_nonneg.mpr lt)).trans ?_
    have l := deficit hr hx ((div_le_iff₀ (by positivity)).mp lt)
    have a : (2-x^2/r^2)*r ≤ 1 + |F (r^2) 3 x|/r^2 := by
      field_simp
      linarith only [l]
    refine a.trans (add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _)
      rp (show r ≤ r^2 by nlinarith)) _)
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gt)
    (sub_nonneg.mpr (L_bounds hr).1)).trans (by positivity)

theorem large (hr : 20 ≤ r) (hx : r ≤ |x|) (ne : 2*x+1 ≠ 0) :
    log |2*x+1| ≤ (x^2/r^2-1)*L r - 1 + C*(1+|F (r^2) 3 x|)/r := by
  have rp : 0 < r := by linarith
  have price : |F (r^2) 3 x|/r ≤ C*(1+|F (r^2) 3 x|)/r := by
    refine div_le_div_of_nonneg_right ?_ rp.le
    exact (le_add_of_nonneg_left (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) C_one)
  have short := correction hr hx
  unfold L at short ⊢
  linarith only [outer_log hr hx ne,short,price]

end MooreGap.Price
