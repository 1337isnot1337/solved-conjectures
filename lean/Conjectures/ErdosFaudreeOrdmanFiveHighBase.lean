import Conjectures.ErdosFaudreeOrdmanFiveHighData

/-! Bounds on the two costs of a high neighbor. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

variable {s R h : ℝ}

theorem Good.param (gs : Good s R) : 0 < s := by linarith only [gs.lo]

theorem Good.cap (gs : Good s R) (hs : s ≤ h) : 0 < min h (1+s) :=
  gs.param.trans_le (le_min hs (by linarith))

theorem Good.small_pos (gs : Good s R) (hs : s ≤ h) : 0 < small s R h :=
  div_pos (sq_pos_of_pos gs.pos) (gs.cap hs)

theorem Good.big_pos (gs : Good s R) (hs : s ≤ h) : 0 < big s R h :=
  mul_pos gs.pos (Real.sqrt_pos.mpr (div_pos (by linarith only [gs.param]) (gs.cap hs)))

theorem Good.big_sq (gs : Good s R) (hs : s ≤ h) : big s R h ^ 2 = small s R h * (1+s) := by
  rw [big,mul_pow,Real.sq_sqrt (div_nonneg (by linarith only [gs.param]) (gs.cap hs).le),small]
  ring

theorem Good.small_le (gs : Good s R) (hs : s ≤ h) : small s R h ≤ 1+s := by
  apply (div_le_iff₀ (gs.cap hs)).mpr
  rw [mul_comm]
  exact gs.bound.trans (mul_le_mul_of_nonneg_right (le_min hs (by linarith))
    (by linarith only [gs.param]))

theorem Good.big_le (gs : Good s R) (hs : s ≤ h) : big s R h ≤ 1+s := by
  have e : 0 ≤ 1+s := by linarith only [gs.param]
  apply le_of_sq_le_sq _ e
  rw [gs.big_sq hs,pow_two]
  exact mul_le_mul_of_nonneg_right (gs.small_le hs) e

theorem Good.small_big (gs : Good s R) (hs : s ≤ h) : small s R h ≤ big s R h := by
  apply le_of_sq_le_sq _ (gs.big_pos hs).le
  rw [gs.big_sq hs,pow_two]
  exact mul_le_mul_of_nonneg_left (gs.small_le hs) (gs.small_pos hs).le

theorem Good.value_le (gs : Good s R) (hs : s ≤ h) (a : Shape) : value s R h a ≤ 1+s := by
  unfold value
  split
  · exact gs.small_le hs
  exact gs.big_le hs

end
end ErdosFaudreeOrdmanRectangle.Five.High
