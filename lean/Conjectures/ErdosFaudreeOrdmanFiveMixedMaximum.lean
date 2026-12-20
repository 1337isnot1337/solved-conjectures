import Conjectures.ErdosFaudreeOrdmanFiveMixedCheck

/-!
# Rounding the two scalar maxima in a mixed leaf

For fixed positive w, T increases with its first argument. For
fixed nonnegative u the excess over cu decreases with w. This
allows both real inputs to be replaced by grid bounds.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Grid Real
noncomputable section

private theorem excess {w : ℝ} (hw : 0 < w) (u : ℝ) :
    maximum u w = 42/1000*u + max 0 (42/1000 - 4*u*w)^2 / (16*w) := by
  unfold maximum
  split
  next e => rw [max_eq_left (sub_nonpos.mpr e)]; ring
  next e =>
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge e))]
    field_simp
    ring

theorem maximum_decreasing {u w v : ℝ} (hu : 0 ≤ u) (hw : 0 < w) (h : w ≤ v) :
    maximum u v ≤ maximum u w := by
  rw [excess hw,excess (hw.trans_le h)]
  refine add_le_add_right (div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_) _
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _)) _
  linarith

theorem maximum_increasing {u v w : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hw : 0 < w) :
    maximum u w ≤ maximum v w := by
  have m := mul_le_mul_of_nonneg_right h hw.le
  by_cases a : 42/1000 ≤ 4*u*w
  · rw [maximum,ite_eq_left a,maximum,ite_eq_left (by linarith : 42/1000 ≤ 4*v*w)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  rw [maximum,ite_eq_right a,maximum]
  split
  next b =>
    rw [div_le_iff₀ (by positivity)]
    have low : 42/1000+4*u*w ≤ 2*(42/1000) := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) low 2,b]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)

theorem maximum_mono {u v w z : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hw : 0 < w) (hz : w ≤ z) :
    maximum u z ≤ maximum v w :=
  (maximum_decreasing hu hw hz).trans (maximum_increasing hu h hw)

private theorem max_case (u v : ℕ) : 42/1000 ≤ 4*val u*val v ↔ cost*Q ≤ 4*u*v := by
  rw [← val_cost,val,val,val]
  have hp := q_pos
  have e : ((cost:ℝ)*Q ≤ 4*(u:ℝ)*v) ↔ cost*Q ≤ 4*u*v := by norm_cast
  rw [← e]
  field_simp

theorem upperT_le (u v : ℕ) (hv : 0 < v) :
    maximum (val u) (val v) ≤ val (upperT u v) := by
  have hp := q_pos
  have hq : 0 < Q := by decide
  simp only [maximum,upperT,max_case u v]
  split
  · rw [← val_cost,val,val,val,le_div_iff₀ hp]
    apply up_mono hq
    rw [Nat.cast_mul]
    field_simp
    exact le_rfl
  simp only [← val_cost,val]
  rw [le_div_iff₀ hp]
  apply up_mono (by positivity : 0 < 16*v*Q^2)
  push_cast
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  field_simp
  exact le_of_eq (by ring)

theorem scale_grid {b h : ℕ} (hb : 0 < b) : val (lowerV b h) ≤ scale (val b) (val h) := by
  rw [lowerV,val,div_le_iff₀ q_pos]
  apply lower_mono (by positivity : 0 < 40000*b)
  have hp := q_pos
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  rw [scale,val,val]
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem scale_le {q h q' h' : ℝ} (hq : 0 < q) (hh : 0 ≤ h')
    (high : q ≤ q') (low : h' ≤ h) : scale q' h' ≤ scale q h := by
  unfold scale
  exact div_le_div₀ (by have := hh.trans low; positivity)
    (mul_le_mul_of_nonneg_left low (by positivity)) (by positivity)
    (mul_le_mul_of_nonneg_left high (by norm_num))

end

end ErdosFaudreeOrdmanRectangle.Five.Mixed
