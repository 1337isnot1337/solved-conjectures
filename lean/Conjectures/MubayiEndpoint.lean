import Conjectures.MubayiAttach
import Conjectures.MubayiUpper

/-! When the tree mass exceeds four thirds of the apex mass, the
singleton penalty can be dropped. The remaining cubic is maximized
at an endpoint. -/
namespace LiuMubayiNonjump.Canopy

private theorem endpoints {l x s p C B : ℝ} (hl : 0 ≤ l) (hx : l ≤ x)
    (hs : x ≤ s) (hp : 0 ≤ p)
    (left : l^3*p-C*l^2 ≤ B) (right : s^3*p-C*s^2 ≤ B) :
    x^3*p-C*x^2 ≤ B := by
  rcases le_total (3*x*p) (2*C) with lo|hi
  · have e : (x^2+x*l+l^2)*p-C*(x+l) ≤ 0 := by
      have e₁ := mul_le_mul_of_nonneg_right lo (show 0 ≤ x+l by linarith)
      have e₂ := mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+2*l by linarith))
      linarith only [e₁,e₂]
    linarith only [left,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) e]
  have e : 0 ≤ (s^2+s*x+x^2)*p-C*(s+x) := by
    have e₁ := mul_le_mul_of_nonneg_right hi (show 0 ≤ s+x by linarith)
    have e₂ := mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*s+x by linarith))
    linarith only [e₁,e₂]
  linarith only [right,mul_nonneg (sub_nonneg.mpr hs) e]

private theorem tangent {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z*(1-z)^2/2-116*z^3/405 ≤ 1729937/25920000 := by
  have h := mul_nonneg (sq_nonneg (z-11/40))
    (show 0 ≤ 1-173/810*(z+2*(11/40)) by linarith)
  linarith only [h,hz]

theorem attach_endpoint {n : ℕ} {z x t p : ℝ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hs : z+x ≤ 1) (hp : 0 ≤ p) (hu : p ≤ A t)
    (he : 4*z/3 ≤ x) : 27*attached n z x t p ≤ 1729937/960000 := by
  have hz' : z ≤ 1 := by linarith
  have h₀ := sub_nonneg.mpr hz'
  let C := z*(1/2-t*(1-t))
  have h₁ : (4*z/3)^3*p-C*(4*z/3)^2 ≤ 1729937/25920000-z*(1-z)^2/2 := by
    have a := mul_le_mul_of_nonneg_left (hu.trans (A_le_g _)) (pow_nonneg hz 3)
    have b := mul_nonneg (pow_nonneg hz 3) (sq_nonneg (t-1/2))
    unfold C
    unfold g at a
    linarith only [a,b,tangent hz hz']
  have h₂ : (1-z)^3*p-C*(1-z)^2 ≤ 1729937/25920000-z*(1-z)^2/2 := by
    have j := (join_upper hz h₀ (le_refl 0) (by linarith) hu
      (le_refl (A t))).trans (A_le_g _)
    unfold joinVal g at j
    unfold C
    linarith only [j]
  have h := endpoints (by positivity : 0 ≤ 4*z/3) he
    (by linarith : x ≤ 1-z) hp h₁ h₂
  have d : 0 ≤ z*((1-z-x)^2/(2*n)) := by positivity
  unfold C at h
  unfold attached
  linarith only [d,h]

end LiuMubayiNonjump.Canopy
