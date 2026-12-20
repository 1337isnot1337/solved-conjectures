import Conjectures.MubayiPolys

/-! The apex stays near one third. Factoring each cubic gap at its
maximizer gives a uniform negative bound for the quadratic terms,
hence a small sum of squared block masses. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

def slope (z s : ℝ) := max (g*s-z/4) (s/27-z/6)

theorem mass_peak {z s w : ℝ} (hs : 0 ≤ s) (total : z+s = 1) (hw : 0 ≤ w) (small : w ≤ s^2)
    (test : 2/27-1/100000 ≤ z*s^2/2 + slope z s*w) :
    3/10 ≤ z ∧ z ≤ 2/5 ∧ w ≤ (1/20)^2 := by
  have drop : slope z s ≤ 0 := by
    by_contra! pos
    have large := test.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left small pos.le))
    rw [show z = 1-s by linarith] at large
    unfold slope g at large
    rcases le_total (1/15*s-(1-s)/4) (s/27-(1-s)/6) with h|h
    · rw [max_eq_right h] at large
      have gap : 0 ≤ (s-3/4)^2*(8/27*s+1/9) := by positivity
      linarith only [gap,large]
    rw [max_eq_left h] at large
    have gap : 0 ≤ (s-10/11)^2*(11/60*s+1/12) := by positivity
    linarith only [gap,large]
  have peak : z*s^2/2 + (s-2/3)^2*(s/2+1/6) = 2/27 := by
    rw [show z = 1-s by linarith]
    ring
  have loss := mul_nonpos_of_nonpos_of_nonneg drop hw
  have near : (s-2/3)^2 ≤ 6/100000 := by
    linarith only [peak,test,loss,mul_nonneg (sq_nonneg (s-2/3)) hs]
  have lower : 3/10 ≤ z := by nlinarith only [total,near,sq_nonneg (s-7/10)]
  have upper : z ≤ 2/5 := by nlinarith only [total,near,sq_nonneg (s-3/5)]
  have coeff : slope z s ≤ -(1/50) := by
    unfold slope g
    apply max_le <;> linarith
  have gap : 0 ≤ (s-2/3)^2*(s/2+1/6) := by positivity
  exact ⟨lower,upper,by linarith only [gap,peak,test,mul_le_mul_of_nonneg_right coeff hw]⟩

end
end LiuMubayiNonjump.Canopy
