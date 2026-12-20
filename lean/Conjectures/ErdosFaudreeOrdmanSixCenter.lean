import Conjectures.ErdosFaudreeOrdmanSixConvex

/-! The two endpoint tests suffice for arbitrary center penalties in
the untilted case with zero off-diagonal error. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
noncomputable section

variable {s t h R P A : ℝ}

theorem large_nn (hr : 0 ≤ R) (s h : ℝ) : 0 ≤ large 1 R s h := by
  unfold large
  positivity

private theorem cancel (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (R P : ℝ) :
    factor s t h * Real.sqrt (large 1 R s h * large 1 P t h) =
      Real.sqrt (R*P * Real.sqrt (2*(1+s) * (2*(1+t)))) := by
  have ha : 0 < min h (1+s) := by positivity
  have hb : 0 < min h (1+t) := by positivity
  rw [factor,← Real.sqrt_mul (Real.sqrt_nonneg _)]
  congr 1
  unfold large
  rw [one_mul,one_mul]
  calc
    _ = R*P*(Real.sqrt (min h (1+s) * min h (1+t)) *
        (Real.sqrt (2*(1+s)/min h (1+s)) * Real.sqrt (2*(1+t)/min h (1+t)))) := by ring
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*(1+s)/min h (1+s)),
        ← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
      congr 2
      field_simp

private theorem left (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (hle : t ≤ s)
    (hr : 2*R^2 ≤ s*(1+s)) (hp : 2*P^2 ≤ t*(1+t)) :
    Real.sqrt (large 1 R s s * large 1 P t s) ≤ 1+t := by
  have r : (large 1 R s s)^2 ≤ (1+s)^2 := by
    rw [large,one_mul,min_eq_left (by linarith),mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [hp,hr]
  have p : (large 1 P t s)^2 * s ≤ t*(1+t)^2 := by
    rw [large,one_mul,min_eq_left (by linarith),mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [hp,hr]
  have rat : t*(1+s)^2 ≤ s*(1+t)^2 := by
    have hst : s*t ≤ 1 := (mul_le_of_le_one_left ht.le hs').trans (hle.trans hs')
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hst)]
  rw [Real.sqrt_le_left (by linarith)]
  have bound : (large 1 R s s * large 1 P t s)^2 ≤ ((1+t)^2)^2 := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_pow,mul_assoc]
    refine (mul_le_mul r p (by positivity) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right rat (sq_nonneg (1+t))]
  nlinarith only [bound,sq_nonneg (1+t)]

private theorem center_ordered (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (hle : t ≤ s)
    (hr : 2*R^2 ≤ s*(1+s)) (hp : 2*P^2 ≤ t*(1+t)) (ha : 1 ≤ A)
    (hh : s ≤ h)
    (box : Real.sqrt (large 1 R s (1+(s+t)/2) * large 1 P t (1+(s+t)/2)) ≤ A*((s+t)/2)) :
    Real.sqrt (large 1 R s h * large 1 P t h) ≤ A * max ((s+t)/2) (1+s+t-h) := by
  let z := Real.sqrt (R*P * Real.sqrt (2*(1+s) * (2*(1+t))))
  have hap : 0 < A := by linarith
  have key : z/A ≤ factor s t h * max ((s+t)/2) (1+s+t-h) := by
    refine center_min hs ht hs' h hh ?_ ?_
    · rw [div_le_iff₀ hap,show z = _ from (cancel hs ht hs R P).symm]
      have bnd := (left hs ht hs' hle hr hp).trans (le_mul_of_one_le_left
        (show 0 ≤ 1+t by linarith) ha)
      linarith only [mul_le_mul_of_nonneg_left bnd (factor_pos hs ht hs).le]
    rw [div_le_iff₀ hap,show z = _ from (cancel hs ht
      (show 0 < 1+(s+t)/2 by linarith) R P).symm]
    linarith only [mul_le_mul_of_nonneg_left box (factor_pos hs ht (by linarith : 0 < 1+(s+t)/2)).le]
  rw [div_le_iff₀ hap,show z = _ from (cancel hs ht (hs.trans_le hh) R P).symm] at key
  exact le_of_mul_le_mul_left (by linarith only [key]) (factor_pos hs ht (hs.trans_le hh))

theorem center (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hr : 2*R^2 ≤ s*(1+s)) (hp : 2*P^2 ≤ t*(1+t)) (ha : 1 ≤ A)
    (hh : s ≤ h) (hh' : t ≤ h) (box : Box 1 1 R P s t A 0) :
    Real.sqrt (large 1 R s h * large 1 P t h) ≤ A * max ((s+t)/2) (1+s+t-h) := by
  have he := box.ll
  rw [zero_mul,add_zero] at he
  rcases le_total t s with hl|hl
  · exact center_ordered hs ht hs' hl hr hp ha hh he
  rw [mul_comm (large 1 R s _),add_comm s t] at he
  rw [mul_comm (large 1 R s _),add_comm s t,show 1+s+t=1+t+s by ring]
  exact center_ordered ht hs ht' hl hp hr ha hh' he

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
