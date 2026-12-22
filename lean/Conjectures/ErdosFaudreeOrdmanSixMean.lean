import Conjectures.ErdosFaudreeOrdmanSixScores

/-! A single quadratic estimate replaces subdivision of the two
score parameters. Write the larger score as m+d and the smaller
as m-d, where m is their mean. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

variable {s t m d : ℝ}

theorem skew (hm : 0 < m) (hd : 0 ≤ d) (le : d ≤ m) :
    (m+d)*(m-d)*Real.sqrt ((1+(m+d))/(1+m)) ≤ 17/16 * m^2 := by
  have bound : Real.sqrt ((1+(m+d))/(1+m)) ≤ 1 + d/(2*m) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h : (1+(m+d))/(1+m) ≤ 1+d/m := by
      rw [div_le_iff₀ (by positivity : 0 < 1+m)]
      field_simp
      linarith
    apply h.trans
    rw [show d/(2*m) = (d/m)/2 by ring]
    nlinarith [sq_nonneg (d/m)]
  refine (mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity)
    (sub_nonneg.mpr le))).trans ?_
  field_simp
  linarith only [mul_nonneg hm.le (sq_nonneg (m-4*d)),pow_nonneg hd 3]

def amp (s m : ℝ) := Real.sqrt (2*(1+s)/min (1+m) (1+s))

theorem amp_ordered (hs : 0 < s) (ht : 0 < t) (h : t ≤ s) :
    s*t*amp s ((s+t)/2)*amp t ((s+t)/2) ≤ 17/8*((s+t)/2)^2 := by
  let m := (s+t)/2
  let d := (s-t)/2
  have hm : 0 < m := by unfold m; positivity
  have h1 : m+d = s := by unfold m d; ring
  have h2 : m-d = t := by unfold m d; ring
  have b := skew hm (show 0 ≤ d by linarith) (by linarith)
  rw [h1,h2] at b
  have ht' : amp t m = Real.sqrt 2 := by
    rw [amp,min_eq_right (by linarith : 1+t ≤ 1+m),
      mul_div_cancel_right₀ _ (by positivity : (1:ℝ)+t ≠ 0)]
  have hs' : amp s m = Real.sqrt 2 * Real.sqrt ((1+s)/(1+m)) := by
    rw [amp,min_eq_left (by linarith : 1+m ≤ 1+s),mul_div_assoc,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  change s*t*amp s m*amp t m ≤ 17/8*m^2
  rw [ht',hs',show s*t*(Real.sqrt 2 * Real.sqrt ((1+s)/(1+m)))*Real.sqrt 2 =
    (Real.sqrt 2)^2*(s*t*Real.sqrt ((1+s)/(1+m))) by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [b]

theorem amp_pair (hs : 0 < s) (ht : 0 < t) :
    s*t*amp s ((s+t)/2)*amp t ((s+t)/2) ≤ 17/8*((s+t)/2)^2 := by
  rcases le_total t s with h|h
  · exact amp_ordered hs ht h
  have b := amp_ordered ht hs h
  rw [add_comm t s] at b
  linarith only [b]

theorem small_le {P : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : s ≤ 1) (hp : 0 ≤ P)
    (h : 2*P^2 ≤ s*(1+s)) :
    small 1 P s (1+(s+t)/2) ≤ large 1 P s (1+(s+t)/2) := by
  let m := min (1+(s+t)/2) (1+s)
  have hm : s ≤ m := le_min (by linarith) (by linarith)
  have pm := hs.trans_le hm
  have hh : 2*P^2 ≤ m*(1+s) := h.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  unfold small large
  rw [one_pow,max_self,one_mul,one_mul]
  change 2*P^2/m ≤ P*Real.sqrt (2*(1+s)/m)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow P,Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg P)]

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
