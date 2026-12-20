import Conjectures.MubayiOptimal
import Conjectures.MubayiSplit

/-! The root estimate improves the range of the child masses. The
conditional objective at every child therefore has parameter ≥ 11/10. -/
namespace LiuMubayiNonjump.Canopy

variable {t a b u v x y κ : ℝ}

private theorem deviation (ht : 43/100 < t)
    (lo : L t ≤ V t - (a-b)^2/4*(t/2-3*g*(1-t))) :
    (a-b)^2 ≤ (34/100*(1-t))^2 := by
  have h : 101/1000 ≤ t/2-3*g*(1-t) := by unfold g; linarith
  have h₁ := mul_le_mul_of_nonneg_left h (div_nonneg (sq_nonneg (a-b)) (by norm_num : (0:ℝ) ≤ 4))
  have h₂ : (1-t)^3 ≤ (57/100)*(1-t)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show 1-t ≤ 57/100 by linarith) (sq_nonneg (1-t))]
  unfold L V g at lo
  unfold g at h₁
  linarith only [lo, h₁, h₂, sq_nonneg (1-t)]

theorem join_sharp (ht : 37/100 < t) (ht' : t < 13/20)
    (ha : (1-t)/4 < a) (hb : (1-t)/4 < b) (hs : t+a+b=1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ g) (hy : 0 ≤ y ∧ y ≤ g)
    (hl : L t ≤ joinVal t a b u v x y) (hk : 3/4 ≤ κ)
    (opt : ∀ z, 0 ≤ z → z ≤ 1 →
      joinVal z ((1-z)*(a/(1-t))) ((1-z)*(b/(1-t))) u v x y + κ*z*(1-z) ≤
      joinVal t a b u v x y + κ*t*(1-t)) :
    43/100 < t ∧ t ≤ 1/2 ∧ (11/10 ≤ κ → 45/100 < t) ∧ 11/10 ≤ t/a ∧ 11/10 ≤ t/b := by
  obtain ⟨lo, hi, strong⟩ := join_root ht ht' ha hb hs hu hv hx hy hk opt
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h := deviation lo (hl.trans (split_upper (by linarith) ha'.le hb'.le hs hx.2 hy.2))
  have ub : |a-b| ≤ 34/100*(1-t) := by
    nlinarith only [h,sq_abs (a-b),abs_nonneg (a-b),show 0 ≤ 34/100*(1-t) by linarith]
  obtain ⟨left,right⟩ := abs_le.mp ub
  exact ⟨lo,hi,strong,(le_div_iff₀ ha').mpr (by linarith),
    (le_div_iff₀ hb').mpr (by linarith)⟩

end LiuMubayiNonjump.Canopy
