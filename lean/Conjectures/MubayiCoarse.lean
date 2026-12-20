import Conjectures.MubayiSplit

/-! First compare the optimum with the test at 9/20. Once the root
mass lies between 7/20 and 13/20, the uncorrected split estimate
excludes the interval up to 37/100. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

variable {κ : ℝ}

private theorem compare_test {w e : ℝ} (hk : 3/4 ≤ κ)
    (test : L (9/20) + κ*(9/20)*(1-9/20) ≤ w + κ*t*(1-t) + 1/100000)
    (bad : t*(1-t) ≤ e) (small : e ≤ 9/20*(1-9/20)) :
    L (9/20) + 3/4*(9/20*(1-9/20)-e) ≤ w + 1/100000 := by
  have lose := mul_nonneg (sub_nonneg.mpr hk)
    (sub_nonneg.mpr (bad.trans small))
  linarith only [lose,test,bad]

private theorem V_near (lo : 7/20 ≤ t) (hi : t ≤ 37/100) : V t ≤ V (7/20) := by
  have quad : 0 ≤ 7/10*(t+7/20)-13/40-43/120*(t^2+t*(7/20)+(7/20)^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 37/100+t by linarith)]
  unfold V g
  linarith only [mul_nonneg (sub_nonneg.mpr lo) quad]

theorem coarse_root (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : t+a+b=1)
    (hx : x ≤ g) (hy : y ≤ g) (upper : joinVal t a b u v x y ≤ g)
    (hk : 3/4 ≤ κ)
    (test : L (9/20) + κ*(9/20)*(1-9/20) ≤ joinVal t a b u v x y + κ*t*(1-t) + 1/100000) :
    37/100 < t ∧ t < 13/20 := by
  have middle : 7/20*(13/20) < t*(1-t) := by
    by_contra! bad
    have h := compare_test hk test bad (by norm_num)
    unfold L at h
    unfold g at upper
    linarith only [h,upper]
  have lo : 7/20 < t := by nlinarith only [middle,sq_nonneg (t-7/20)]
  have hi : t < 13/20 := by nlinarith only [middle,sq_nonneg (t-13/20)]
  refine ⟨?_,hi⟩
  by_contra! bad
  have small : t*(1-t) ≤ 37/100*(63/100) := by nlinarith [sq_nonneg (t-37/100)]
  have h := compare_test hk test small (by norm_num)
  have pos : 0 ≤ t/2-3*g*(1-t) := by unfold g; linarith
  have limit := (split_upper (u:=u) (v:=v) ht ha hb sum hx hy).trans
    ((sub_le_self _ (mul_nonneg (by positivity) pos)).trans (V_near lo.le bad))
  unfold L at h
  unfold V g at limit
  linarith only [h,limit]

end
end LiuMubayiNonjump.Canopy
