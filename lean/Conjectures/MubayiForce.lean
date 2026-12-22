import Conjectures.MubayiCoarse
import Conjectures.MubayiUpper

/-! The same-root test now excludes a gap of half the remaining
mass. In particular a near optimum forces both child parameters
to exceed three quarters. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

variable {κ : ℝ}

theorem force (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : t+a+b=1)
    (hx : x ≤ g) (hy : y ≤ g) (upper : joinVal t a b u v x y ≤ g)
    (hk : 3/4 ≤ κ)
    (test : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      L q + κ*q*(1-q) ≤ joinVal t a b u v x y + κ*t*(1-t) + 1/100000) :
    37/100 < t ∧ t < 13/20 ∧ (1-t)/4 < a ∧ a < 3*(1-t)/4 ∧
      (1-t)/4 < b ∧ b < 3*(1-t)/4 ∧ 3/4 < t/a ∧ 3/4 < t/b := by
  obtain ⟨lo,hi⟩ := coarse_root ht ha hb sum hx hy upper hk
    (test (9/20) (by norm_num) (by norm_num))
  have same := test t ht (by linarith)
  have split := split_upper (u:=u) (v:=v) ht ha hb sum hx hy
  have close : (a-b)^2 < ((1-t)/2)^2 := by
    by_contra! wide
    have gap : 1/200 ≤ t/2-3*g*(1-t)-4*(g-3/64)*(1-t) := by
      unfold g
      linarith
    have pos : 0 ≤ t/2-3*g*(1-t) := by unfold g; linarith
    have large : (7/20)^2 ≤ (1-t)^2 := by nlinarith [sq_nonneg (13/20-t)]
    have margin := mul_le_mul large gap (by norm_num) (sq_nonneg _)
    have hloss := mul_le_mul_of_nonneg_right wide pos
    unfold L at same
    unfold V at split
    linarith only [hloss,margin,split,same]
  have h1 : (a-b) < (1-t)/2 := by
    by_contra! he
    have he' : 0 ≤ (1-t)/2 := by linarith
    have h := mul_self_le_mul_self he' he
    linarith only [h,close]
  have h2 : (b-a) < (1-t)/2 := by
    by_contra! he
    have he' : 0 ≤ (1-t)/2 := by linarith
    have h := mul_self_le_mul_self he' he
    linarith only [h,close]
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  exact ⟨lo,hi,by linarith,by linarith,by linarith,by linarith,
    (lt_div_iff₀ pa).mpr (by linarith),(lt_div_iff₀ pb).mpr (by linarith)⟩

end
end LiuMubayiNonjump.Canopy
