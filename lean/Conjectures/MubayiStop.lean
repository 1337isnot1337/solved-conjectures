import Conjectures.MubayiPolys

/-! Check both cubic bounds in the two affine coordinates of the
intervals [0,1/5] and [1/5,1]. Completing the square handles the
single negative coefficient on the second interval. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

theorem H_le_A (ht : 0 ≤ t) (ht' : t ≤ 1) : H t ≤ A t := by
  unfold H A g
  by_cases h : t ≤ 1/5
  · rw [max_eq_right (sub_nonpos.mpr h)]
    let a := 1-5*t
    let b := 5*t
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; positivity
    have p : 0 ≤ 20*a^3 + 35*a^2*b + 20*a*b^2 + 4*b^3 := by positivity
    unfold a b at p
    linarith only [p]
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  let a := 5*(1-t)/4
  let b := (5*t-1)/4
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have q : 0 ≤ 5*a^2-25*a*b+51*b^2 := by
    linarith only [sq_nonneg (10*a-25*b),sq_nonneg b]
  have p : 0 ≤ a*(5*a^2-25*a*b+51*b^2)+b^3 :=
    add_nonneg (mul_nonneg ha q) (pow_nonneg hb _)
  unfold a b at p
  linarith only [p]

theorem V_le_A (ht : 0 ≤ t) (ht' : t ≤ 1) : V t ≤ A t := by
  unfold V A g
  by_cases h : t ≤ 1/5
  · rw [max_eq_right (sub_nonpos.mpr h)]
    let a := 1-5*t
    let b := 5*t
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; positivity
    have p : 0 ≤ 750*a^3 + 1275*a^2*b + 720*a*b^2 + 152*b^3 := by positivity
    unfold a b at p
    linarith only [p]
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  let a := 5*(1-t)/4
  let b := (5*t-1)/4
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have q : 0 ≤ 19*a^2-75*a*b+255*b^2 := by
    linarith only [sq_nonneg (38*a-75*b),sq_nonneg b]
  have p : 0 ≤ a*(19*a^2-75*a*b+255*b^2)+5*b^3 :=
    add_nonneg (mul_nonneg ha q) (by positivity)
  unfold a b at p
  linarith only [p]

end
end LiuMubayiNonjump.Canopy
