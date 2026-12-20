import Conjectures.ABSSNumPower

namespace ABSS.Numeric
open Real Filter
noncomputable section

private theorem polynomial {B d r L : ℝ} (bp : 0 ≤ B) (dp : 0 ≤ d)
    (rp : 0 ≤ r) (lo : 1 ≤ L) (bs : B ≤ L) (bd : B*d ≤ L) :
    4*((1+2*B*d)^6+1)*Round.groupRisk B d r ≤ 128480*L^8*r := by
  have lp := zero_le_one.trans lo
  have center : 1+2*B*d ≤ 3*L := by linarith only [lo,bd]
  have l6 := one_le_pow₀ lo (n:=6)
  have degree : (1+2*B*d)^6+1 ≤ 730*L^6 := by
    linarith only [pow_le_pow_left₀ (by positivity) center 6,l6]
  have side : 2*r + (2*(1+2*B*d)*r + 2*B*r) ≤ 10*L*r := by
    linarith only [mul_le_mul_of_nonneg_right center rp,mul_le_mul_of_nonneg_right bs rp,
      mul_le_mul_of_nonneg_right lo rp]
  have price : Round.groupRisk B d r ≤ 44*L^2*r := by
    unfold Round.groupRisk
    have a := mul_le_mul (mul_le_mul_of_nonneg_left bs (by norm_num : (0:ℝ) ≤ 2))
      side (by positivity) (by positivity)
    linarith only [a,mul_le_mul_of_nonneg_right (one_le_pow₀ lo (n:=2)) rp]
  have nn : 0 ≤ Round.groupRisk B d r := by unfold Round.groupRisk; positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left degree (by norm_num : (0:ℝ) ≤ 4))
    price nn (by positivity)).trans_eq (by ring)

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.budget (bp : 0 < B) (hi : B ≤ d^6) :
    4*((1+2*B*d)^6+1)*Round.groupRisk B d (d^(-100:ℝ)) ≤ 1 := by
  have dp := h.pos
  have l : B*d ≤ d^7 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hi dp.le
  have bs : B ≤ d^7 := (le_mul_of_one_le_right bp.le h.d1).trans l
  refine (polynomial bp.le dp.le (by positivity) (one_le_pow₀ h.d1) bs l).trans ?_
  rw [mul_assoc,← pow_mul,← rpow_natCast,← rpow_add dp]
  exact (h.absorb (b:=0) (by norm_num) (by norm_num)).trans_eq (rpow_zero _)

end
end ABSS.Numeric
