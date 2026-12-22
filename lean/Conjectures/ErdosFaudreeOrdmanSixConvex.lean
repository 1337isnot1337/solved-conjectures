import Conjectures.ErdosFaudreeOrdmanSixDemand

/-! Interpolating in the center penalty. After clearing fourth roots,
the payment is a product of an increasing concave function and a
decreasing affine function up to the midpoint, and increasing thereafter. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
noncomputable section

variable {s t a b h u v : ℝ}

private theorem geom {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*Real.sqrt (x*y) + v*Real.sqrt (z*w) ≤
      Real.sqrt ((u*x+v*z)*(u*y+v*w)) := by
  have cross : 2*Real.sqrt (x*y)*Real.sqrt (z*w) ≤ x*w+z*y := by
    have eq : (Real.sqrt (x*y)*Real.sqrt (z*w))^2 = x*y*(z*w) := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg hx hy),Real.sq_sqrt (mul_nonneg hz hw)]
    nlinarith only [eq,sq_nonneg (x*w-z*y),mul_nonneg hx hw,mul_nonneg hz hy]
  apply Real.le_sqrt_of_sq_le
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hx hy),Real.sq_sqrt (mul_nonneg hz hw)]
  linarith only [mul_le_mul_of_nonneg_left cross (mul_nonneg hu hv)]

def factor (s t h : ℝ) := Real.sqrt (Real.sqrt (min h (1+s) * min h (1+t)))

private theorem mix_min (s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (hh : u*a+v*b=h) :
    u*min a (1+s)+v*min b (1+s) ≤ min h (1+s) := by
  apply le_min
  · rw [← hh]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
  calc
    _ ≤ u*(1+s)+v*(1+s) := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    _ = _ := by rw [← add_mul,hs,one_mul]

private theorem mix_factor (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u+v=1) (hh : u*a+v*b=h) :
    u*factor s t a+v*factor s t b ≤ factor s t h := by
  have as' : 0 ≤ min a (1+s) := le_min ha (by linarith)
  have at' : 0 ≤ min a (1+t) := le_min ha (by linarith)
  have bs' : 0 ≤ min b (1+s) := le_min hb (by linarith)
  have bt' : 0 ≤ min b (1+t) := le_min hb (by linarith)
  have key := (geom as' at' bs' bt' hu hv).trans (Real.sqrt_le_sqrt
    (mul_le_mul (mix_min s hu hv hsum hh) (mix_min t hu hv hsum hh)
      (by positivity) (le_min (by rw [← hh]; positivity) (by linarith))))
  have outer := geom (Real.sqrt_nonneg (min a (1+s)*min a (1+t)))
    zero_le_one (Real.sqrt_nonneg (min b (1+s)*min b (1+t))) zero_le_one hu hv
  simp only [mul_one,hsum] at outer
  exact outer.trans (Real.sqrt_le_sqrt key)

theorem factor_pos (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) : 0 < factor s t h := by
  unfold factor
  positivity

theorem factor_mono (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (he : a ≤ b) :
    factor s t a ≤ factor s t b := by
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (min_le_min_right _ he) (min_le_min_right _ he)
    (le_min ha.le (by linarith)) (le_min (ha.le.trans he) (by linarith))

/-- The product of the denominator and the required payment assumes
its minimum at the larger score or at one plus the mean. -/
theorem center_min (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1)
    (h : ℝ) (hh : s ≤ h) {z : ℝ}
    (left : z ≤ factor s t s * (1+t))
    (right : z ≤ factor s t (1+(s+t)/2) * ((s+t)/2)) :
    z ≤ factor s t h * max ((s+t)/2) (1+s+t-h) := by
  let b := 1+(s+t)/2
  have hl : s < b := by unfold b; linarith
  have bp := hs.trans hl
  rcases le_or_gt b h with hbh|hbh
  · exact right.trans (mul_le_mul (factor_mono hs ht bp hbh) (le_max_left _ _)
      (by linarith) (factor_pos hs ht (hs.trans_le hh)).le)
  let u := (b-h)/(b-s)
  let v := (h-s)/(b-s)
  have hd := sub_pos.mpr hl
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hbh.le) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hh) hd.le
  have hsum : u+v=1 := by unfold u v; field_simp; ring
  have he : u*s+v*b=h := by unfold u v; field_simp; ring
  have pay : u*(1+t)+v*((s+t)/2) = 1+s+t-h := by
    unfold b at he
    linarith only [he,hsum,congrArg (· * s) hsum,congrArg (· * t) hsum]
  calc
    z = u*z+v*z := by rw [← add_mul,hsum,one_mul]
    _ ≤ u*(factor s t s * (1+t)) + v*(factor s t b * ((s+t)/2)) :=
      add_le_add (mul_le_mul_of_nonneg_left left hu) (mul_le_mul_of_nonneg_left right hv)
    _ ≤ (u*factor s t s+v*factor s t b)*(u*(1+t)+v*((s+t)/2)) := by
      have h1 := sub_nonneg.mpr (factor_mono hs ht hs hl.le)
      have h2 : 0 ≤ 1+t-(s+t)/2 := by linarith
      linarith only [mul_nonneg (mul_nonneg hu hv) (mul_nonneg h1 h2),
        congrArg (· * (u*(factor s t s*(1+t))+v*(factor s t b*((s+t)/2)))) hsum]
    _ ≤ _ := mul_le_mul (mix_factor hs.le bp.le hs.le ht.le hu hv hsum he)
      (pay.le.trans (le_max_right _ _)) (by positivity) (factor_pos hs ht (hs.trans_le hh)).le

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
