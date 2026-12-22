import Conjectures.ErdosFaudreeOrdmanFiveHighData

/-! A secant bound in square-root coordinates. Below √(5/2) the
difference factors into nonnegative terms. Above it the slack
is capped by three halves of the cost. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

variable {a x y z w : ℝ}

private theorem curved (pa : 0 < a) (ax : a ≤ x) (xy : x ≤ y) (top : y ≤ 8/5*a)
    (hz : a^2*z ≤ y^2*(y^2-a^2)) (hw : x^2*(x^2-a^2) ≤ a^2*w) :
    (x-a)^2 * z ≤ (y-a)^2 * w := by
  have px := pa.trans_le ax
  have py := px.trans_le xy
  have key : 0 ≤ a*(x^2+y^2) + a^2*(x+y) - x*y*(x+y) := by
    have lo : x*y ≤ 64/25*a^2 := by
      have h := mul_le_mul (xy.trans top) top py.le (by positivity)
      linarith only [h]
    have e : 0 ≤ 2*a - 5/8*(x+y) := by linarith only [top,xy]
    have f : 0 ≤ a^2 - 3/8*(x*y) := by linarith only [lo,sq_nonneg a]
    linarith only [mul_nonneg pa.le (sq_nonneg (x-y)),
      mul_nonneg e (mul_nonneg px.le py.le),mul_nonneg f (add_nonneg px.le py.le)]
  have factor := mul_nonneg (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr ax) (sub_nonneg.mpr (ax.trans xy))) (sub_nonneg.mpr xy)) key
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pa)
  linarith only [factor,mul_le_mul_of_nonneg_left hz (sq_nonneg (x-a)),
    mul_le_mul_of_nonneg_left hw (sq_nonneg (y-a))]

private theorem capped (pa : 0 < a) (ax : a ≤ x) (xy : x ≤ y)
    (hz : z ≤ 3/2*y^2) (hw : 3/2*x^2 ≤ w) :
    (x-a)^2 * z ≤ (y-a)^2 * w := by
  have px := pa.trans_le ax
  have le : (x-a)*y ≤ (y-a)*x := by linarith only [mul_le_mul_of_nonneg_left xy pa.le]
  have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ax) (px.trans_le xy).le) le 2
  linarith only [sq,mul_le_mul_of_nonneg_left hz (sq_nonneg (x-a)),
    mul_le_mul_of_nonneg_left hw (sq_nonneg (y-a))]

theorem secant (pa : 0 < a) (ax : a ≤ x) (xy : x ≤ y)
    (h₁ : a^2*z ≤ y^2*(y^2-a^2)) (h₂ : z ≤ 3/2*y^2)
    (hw : x^2*(x^2-a^2) ≤ a^2*w) :
    (x-a)^2 * z ≤ (y-a)^2 * w := by
  let r := Real.sqrt (5/2) * a
  have pr : 0 < r := by unfold r; positivity
  have eq : r^2 = 5/2*a^2 := by
    unfold r
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have ar : a < r := by nlinarith [sq_pos_of_pos pa]
  have top : r ≤ 8/5*a := by nlinarith [sq_pos_of_pos pa]
  rcases le_total y r with e|e
  · exact curved pa ax xy (e.trans top) h₁ hw
  rcases le_total r x with l|l
  · refine capped pa ax xy h₂ ?_
    have sq := pow_le_pow_left₀ pr.le l 2
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pa)
    linarith only [hw,mul_le_mul_of_nonneg_left (eq.ge.trans sq) (sq_nonneg x)]
  have first := curved pa ax l top (z:=3/2*r^2)
    (by linarith only [congrArg (fun u : ℝ => u*r^2) eq]) hw
  have last := capped pa ar.le e h₂ (le_refl (3/2*r^2))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr ar))
  linarith only [mul_le_mul_of_nonneg_left first (sq_nonneg (y-a)),
    mul_le_mul_of_nonneg_left last (sq_nonneg (x-a))]

end
end ErdosFaudreeOrdmanRectangle.Five.High
