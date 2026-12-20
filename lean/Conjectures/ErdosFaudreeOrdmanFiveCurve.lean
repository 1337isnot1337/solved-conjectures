import Conjectures.ErdosFaudreeOrdmanFiveSecant

/-! Transfer of linear comparisons in square-root coordinates
from the two endpoint choices to a directed neighbor cost. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

variable {b J L B C M p m n : ℝ}

private theorem interpolate {a x y w z : ℝ} (ax : a < x) (xy : x ≤ y)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hn : 0 ≤ n)
    (le : (x-a)^2*z ≤ (y-a)^2*w)
    (left : a*m ≤ p) (right : y*m ≤ p+n*Real.sqrt z) :
    x*m ≤ p+n*Real.sqrt w := by
  have e : (x-a)*Real.sqrt z ≤ (y-a)*Real.sqrt w := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr (ax.le.trans xy)) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hz]
    exact le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (ax.trans_le xy))
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ax.le),mul_le_mul_of_nonneg_left e hn]

theorem standard (hm : 0 ≤ m) (hn : 0 ≤ n)
    (pl : 0 < L) (pb : 0 ≤ b) (jb : b ≤ J) (bb : b ≤ B) (bc : B ≤ C)
    (eq : B^2 = L*C) (le : b^2 ≤ L*J)
    (left : Real.sqrt L*m ≤ p)
    (right : Real.sqrt B*m ≤ p + n*Real.sqrt (min (C-B) (3/2*B))) :
    Real.sqrt b*m ≤ p+n*Real.sqrt (J-b) := by
  have pB := pb.trans bb
  have hz : 0 ≤ min (C-B) (3/2*B) :=
    le_min (sub_nonneg.mpr bc) (mul_nonneg (by norm_num) pB)
  rcases le_or_gt (Real.sqrt b) (Real.sqrt L) with e|e
  · exact (mul_le_mul_of_nonneg_right e hm).trans
      (left.trans (le_add_of_nonneg_right (mul_nonneg hn (Real.sqrt_nonneg _))))
  refine interpolate e (Real.sqrt_le_sqrt bb) (sub_nonneg.mpr jb) hz hn ?_ left right
  apply secant (Real.sqrt_pos.mpr pl) e.le (Real.sqrt_le_sqrt bb)
  · rw [Real.sq_sqrt pl.le,Real.sq_sqrt pB]
    linarith only [eq,mul_le_mul_of_nonneg_left (min_le_left (C-B) (3/2*B)) pl.le]
  · rw [Real.sq_sqrt pB]
    exact min_le_right _ _
  rw [Real.sq_sqrt pb,Real.sq_sqrt pl.le]
  linarith only [le]

theorem improved (hp : 0 ≤ p) (hn : 0 ≤ n)
    (pl : 0 < L) (pb : 0 ≤ b) (jb : b ≤ J) (bb : b ≤ B) (pB : 0 < B)
    (pC : 0 ≤ C) (pM : 0 ≤ M) (mj : M ≤ J)
    (eq : B^2 = L*C) (le : b^2 ≤ L*J)
    (right : Real.sqrt B*m ≤ p + n*Real.sqrt (Real.sqrt (C*M) - B)) :
    Real.sqrt b*m ≤ p+n*Real.sqrt (J-b) := by
  have pJ := pb.trans jb
  have e : b * Real.sqrt (C*M) ≤ J * B := by
    apply le_of_sq_le_sq _ (mul_nonneg pJ pB.le)
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg pC pM),eq]
    linarith only [mul_le_mul le (mul_le_mul_of_nonneg_left mj pC)
      (mul_nonneg pC pM) (mul_nonneg pl.le pJ)]
  have r : Real.sqrt b * Real.sqrt (Real.sqrt (C*M) - B) ≤
      Real.sqrt B * Real.sqrt (J-b) := by
    rw [← Real.sqrt_mul pb,← Real.sqrt_mul pB.le]
    exact Real.sqrt_le_sqrt (by linarith only [e])
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr pB)
  linarith only [mul_le_mul_of_nonneg_left right (Real.sqrt_nonneg b),
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt bb) hp,
    mul_le_mul_of_nonneg_left r hn]

end
end ErdosFaudreeOrdmanRectangle.Five.High
