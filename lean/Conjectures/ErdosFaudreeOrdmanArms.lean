import Conjectures.ErdosFaudreeOrdmanDual

/-! Two covering cliques. Each peripheral mass interacts only with
the centre. For each range of the mass ratio two mixed profiles
suffice. The common linear term is 1/8 times the product of the
masses. This proves the estimate needed for the limit. -/

namespace ErdosFaudreeOrdmanRectangle.Two
open Finset
noncomputable section

def Arm (h d p : ℝ) : Prop :=
  ∀ a b : ℕ, (a:ℝ)*b*p ≤ 1 + a*((a:ℝ)-1)/2*h + b*((b:ℝ)-1)/2*d

variable {h d p x y : ℝ}

private theorem step (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (H D C : ℝ) (bound : p ≤ H*h + D*d + C)
    (l : H*y ≤ x/4) (r : D*x ≤ y/2) (u : C*y ≤ y/8 + x/128) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  linarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_right l (mul_nonneg hx hh),
    mul_le_mul_of_nonneg_right r (mul_nonneg hy hd),
    mul_le_mul_of_nonneg_right u hx]

private theorem range0 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : y ≤ (15/128)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (17/8) 0 (23/120)
  · have a := hp 5 1
    have b := hp 6 1
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range1 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (15/128)*x ≤ y) (hi : y ≤ (6/29)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (29/24) (7/120) (13/80)
  · have a := hp 4 1
    have b := hp 5 2
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range2 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (6/29)*x ≤ y) (hi : y ≤ (6/23)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (23/24) (11/120) (2/15)
  · have a := hp 2 1
    have b := hp 5 2
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range3 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (6/23)*x ≤ y) (hi : y ≤ (12/35)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (35/48) (37/288) (37/288)
  · have a := hp 3 2
    have b := hp 4 2
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range4 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (12/35)*x ≤ y) (hi : y ≤ (3/7)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (7/12) (1/6) (5/36)
  · have a := hp 3 2
    have b := hp 6 3
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range5 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (3/7)*x ≤ y) (hi : y ≤ (1/2)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (1/2) (1/5) (11/80)
  · have a := hp 3 2
    have b := hp 5 4
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range6 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (1/2)*x ≤ y) (hi : y ≤ (4/7)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (7/16) (1/4) (1/8)
  · have a := hp 2 2
    have b := hp 4 3
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range7 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (4/7)*x ≤ y) (hi : y ≤ (9/14)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (7/18) (5/18) (7/54)
  · have a := hp 3 2
    have b := hp 3 3
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range8 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (9/14)*x ≤ y) (hi : y ≤ (18/23)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (23/72) (23/72) (29/216)
  · have a := hp 2 2
    have b := hp 3 3
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range9 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (18/23)*x ≤ y) (hi : y ≤ (9/10)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (5/18) (7/18) (7/54)
  · have a := hp 2 3
    have b := hp 3 3
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range10 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (9/10)*x ≤ y) (hi : y ≤ 1*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (1/4) (7/16) (1/8)
  · have a := hp 2 2
    have b := hp 3 4
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range11 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : 1*x ≤ y) (hi : y ≤ (6/5)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (5/24) (1/2) (1/8)
  · have a := hp 2 3
    have b := hp 3 4
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range12 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (6/5)*x ≤ y) (hi : y ≤ (18/13)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (13/72) (41/72) (1/8)
  · have a := hp 2 3
    have b := hp 3 5
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range13 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (18/13)*x ≤ y) (hi : y ≤ (8/5)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (5/32) (11/16) (11/96)
  · have a := hp 2 4
    have b := hp 3 4
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range14 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (8/5)*x ≤ y) (hi : y ≤ (60/29)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (29/240) (19/24) (29/240)
  · have a := hp 2 4
    have b := hp 2 5
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range15 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (60/29)*x ≤ y) (hi : y ≤ (30/11)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (11/120) 1 (43/360)
  · have a := hp 1 3
    have b := hp 2 5
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range16 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (30/11)*x ≤ y) (hi : y ≤ 4*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (1/16) (21/16) (1/8)
  · have a := hp 1 4
    have b := hp 2 6
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range17 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : 4*x ≤ y) (hi : y ≤ (54/7)*x) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy (7/216) 2 (25/216)
  · have a := hp 1 5
    have b := hp 2 9
    norm_num at a b
    linarith only [a,b]
  all_goals linarith

private theorem range18 (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : (54/7)*x ≤ y) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  apply step hh hd hx hy 0 (7/2) (1/8)
  · have a := hp 1 8
    norm_num at a
    linarith only [a]
  all_goals linarith

theorem arm (hp : Arm h d p) (hh : 0 ≤ h) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y*p ≤ x^2*h/4 + y^2*d/2 + x*y/8 + x^2/128 := by
  rcases le_total y ((15/128)*x) with hi|lo0
  · exact range0 hp hh hd hx hy hi
  rcases le_total y ((6/29)*x) with hi|lo1
  · exact range1 hp hh hd hx hy lo0 hi
  rcases le_total y ((6/23)*x) with hi|lo2
  · exact range2 hp hh hd hx hy lo1 hi
  rcases le_total y ((12/35)*x) with hi|lo3
  · exact range3 hp hh hd hx hy lo2 hi
  rcases le_total y ((3/7)*x) with hi|lo4
  · exact range4 hp hh hd hx hy lo3 hi
  rcases le_total y ((1/2)*x) with hi|lo5
  · exact range5 hp hh hd hx hy lo4 hi
  rcases le_total y ((4/7)*x) with hi|lo6
  · exact range6 hp hh hd hx hy lo5 hi
  rcases le_total y ((9/14)*x) with hi|lo7
  · exact range7 hp hh hd hx hy lo6 hi
  rcases le_total y ((18/23)*x) with hi|lo8
  · exact range8 hp hh hd hx hy lo7 hi
  rcases le_total y ((9/10)*x) with hi|lo9
  · exact range9 hp hh hd hx hy lo8 hi
  rcases le_total y (1*x) with hi|lo10
  · exact range10 hp hh hd hx hy lo9 hi
  rcases le_total y ((6/5)*x) with hi|lo11
  · exact range11 hp hh hd hx hy lo10 hi
  rcases le_total y ((18/13)*x) with hi|lo12
  · exact range12 hp hh hd hx hy lo11 hi
  rcases le_total y ((8/5)*x) with hi|lo13
  · exact range13 hp hh hd hx hy lo12 hi
  rcases le_total y ((60/29)*x) with hi|lo14
  · exact range14 hp hh hd hx hy lo13 hi
  rcases le_total y ((30/11)*x) with hi|lo15
  · exact range15 hp hh hd hx hy lo14 hi
  rcases le_total y (4*x) with hi|lo16
  · exact range16 hp hh hd hx hy lo15 hi
  rcases le_total y ((54/7)*x) with hi|lo17
  · exact range17 hp hh hd hx hy lo16 hi
  exact range18 hp hh hd hx hy lo17

end
end ErdosFaudreeOrdmanRectangle.Two
