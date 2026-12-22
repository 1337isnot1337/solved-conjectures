import Conjectures.MubayiPenalty
import Conjectures.MubayiStop
import Conjectures.MubayiSplit

/-! The corrected one-sided bound and the equal split bound suffice
because the corrected expression is affine in the product ab. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

def U (t : ℝ) := t*(1-t)^2/4+(g-correction t)*(1-t)^3

theorem U_le_A (ht : 0 ≤ t) (ht' : t ≤ 1) : U t ≤ A t := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+9*t)
  have cancel := congrArg (fun x : ℝ => x*(1-t)^3) (correction_mul ht)
  unfold U A g
  by_cases h : t ≤ 1/5
  · rw [max_eq_right (sub_nonpos.mpr h)]
    let a := 1-5*t
    let b := 5*t
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; positivity
    have p : 0 ≤ 750*a^3*b + 675*a^2*b^2 + 1190*a*b^3 + 1004*b^4 := by positivity
    unfold a b at p
    linarith only [p,cancel]
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  let a := 5*(1-t)/4
  let b := (5*t-1)/4
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have p : 0 ≤ 502*a^4 + 7660*a^3*b + 36600*a^2*b^2 + 64100*a*b^3 + 1250*b^4 := by
    positivity
  unfold a b at p
  linarith only [p,cancel]

theorem join_upper (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : t+a+b=1)
    (hx : x ≤ A u) (hy : y ≤ A v) : joinVal t a b u v x y ≤ A t := by
  have ht' : t ≤ 1 := by linarith
  have lx := child_penalty ht ha (by linarith) hx
  have ly := child_penalty ht hb (by linarith) hy
  apply (join_affine sum lx ly).trans
  rcases le_total (t/2-3*(g-correction t)*(1-t)) 0 with h|h
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) h)).trans
      (U_le_A ht ht')
  have pair : a*b ≤ (1-t)^2/4 := by
    rw [show 1-t = a+b by linarith]
    linarith only [sq_nonneg (a-b)]
  refine le_trans ?_ (V_le_A ht ht')
  have loss := mul_nonneg (correction_nonneg ht) (pow_nonneg (sub_nonneg.mpr ht') 3)
  unfold V
  linarith only [loss,mul_le_mul_of_nonneg_right pair h]

end
end LiuMubayiNonjump.Canopy
