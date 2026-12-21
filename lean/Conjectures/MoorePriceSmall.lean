import Conjectures.MoorePriceBasic

/-! The linear factor at the middle cluster gives a logarithmic saving. -/

namespace MooreGap.Price
open Real Roots

variable {x r : ℝ}

theorem small_shift (hr : 20 ≤ r) (hx : |x| ≤ r) :
    |2*x+1| * r^2 ≤ 4*(1+|F (r^2) 3 x|) := by
  have sq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at sq
  have a : r^2/2 ≤ |x^2+x/2-2*r^2-1/4| := by
    refine le_trans ?_ (neg_le_abs _)
    nlinarith only [hr,sq,(abs_le.mp hx).2]
  have b := mul_le_mul_of_nonneg_left a (abs_nonneg (2*x+1))
  rw [← abs_mul,shift] at b
  have u := (b.trans (abs_sub _ _))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at u
  linarith only [u]

theorem small (hr : 20 ≤ r) (hx : |x| ≤ r) (ne : 2*x+1 ≠ 0) :
    log |2*x+1| ≤ (x^2/r^2-1)*L r - 1 + C*(1+|F (r^2) 3 x|)/r := by
  have rp : 0 < r := by linarith
  have xp := abs_pos.mpr ne
  have step := log_le_sub_one_of_pos (by positivity : 0 < exp 12 * r * |2*x+1|)
  rw [log_mul (by positivity) xp.ne',log_mul (exp_pos _).ne' rp.ne',log_exp] at step
  have price : exp 12 * r * |2*x+1| ≤ C*(1+|F (r^2) 3 x|)/r := by
    rw [le_div_iff₀ rp,C]
    linarith only [mul_le_mul_of_nonneg_left (small_shift hr hx) (exp_pos 12).le]
  have lp : 0 ≤ L r := le_trans (by norm_num) (L_bounds hr).1
  have correction := mul_nonneg (by positivity : 0 ≤ x^2/r^2) lp
  unfold L at correction ⊢
  linarith only [step,price,correction]

end MooreGap.Price
