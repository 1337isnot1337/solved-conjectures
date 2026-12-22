import Conjectures.SphereFiveSplit
import Conjectures.SphereFiveQuat
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The two roots at the tangent step

For `m ^ 2 = 3` a point on a circle has two neighbours on a nearby circle. In half-angle
coordinates they are the two roots of a quadratic equation.
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion

namespace SphereFive

/-- The forbidden relation between two circles whose centres differ by the half-angle `e`. -/
theorem forb_circles (m s t e : ℝ) : Forb m (B m*K s*B m) (K e*B m*K t*B m) ↔
    m^2*(m^2+1)*((m^2+1)^2*((m^2+1)*(1+s*t)^2-(3-m^2)*(t-s)^2)-16*e*(m^4-1)*(s-t)
      +e^2*(m^6*(1+s^2)*(1+t^2)+m^4*(3*s^2*t^2-s^2-t^2-8*s*t-13)
        +m^2*(3*s^2*t^2-5*s^2-5*t^2-16*s*t+35)+(s^2*t^2-3*s^2-3*t^2-8*s*t-15))) = 0 := by
  have h : N₂ (star (B m*K s*B m)*(K e*B m*K t*B m))-m^2*N₁ (star (B m*K s*B m)*(K e*B m*K t*B m))
      = -(m^2*(m^2+1)*((m^2+1)^2*((m^2+1)*(1+s*t)^2-(3-m^2)*(t-s)^2)-16*e*(m^4-1)*(s-t)
      +e^2*(m^6*(1+s^2)*(1+t^2)+m^4*(3*s^2*t^2-s^2-t^2-8*s*t-13)
        +m^2*(3*s^2*t^2-5*s^2-5*t^2-16*s*t+35)+(s^2*t^2-3*s^2-3*t^2-8*s*t-15)))) := by
    simp [N₁, N₂, B, K]
    ring
  unfold Forb
  constructor
  · intro H; linarith
  · intro H; linarith

/-- Two longitudes on neighbouring circles, in terms of the half difference of the centres. -/
theorem forb_W {m x y s t : ℝ} (h : 1+x*y ≠ 0) :
    Forb m (W m x s) (W m y t) ↔ Forb m (B m*K s*B m) (K ((y-x)/(1+x*y))*B m*K t*B m) := by
  have h2 : 1+x^2 ≠ 0 := by positivity
  have e : K x*(((1+x*y)/(1+x^2) : ℝ)*K ((y-x)/(1+x*y))) = K y := by
    have c1 : (1+x*y)/(1+x^2)*(1-x*((y-x)/(1+x*y))) = 1 := by field_simp; ring
    have c2 : (1+x*y)/(1+x^2)*(x+(y-x)/(1+x*y)) = y := by field_simp; ring
    generalize (1+x*y)/(1+x^2) = c at c1 c2 ⊢
    generalize (y-x)/(1+x*y) = r at c1 c2 ⊢
    apply Complex.ext
    · simp [K]; linear_combination c1
    · simp [K]; linear_combination c2
  have hc : ((1+x*y)/(1+x^2) : ℝ) ≠ 0 := div_ne_zero h h2
  have e2 : W m y t = K x*(K ((y-x)/(1+x*y))*B m*K t*B m*(((1+x*y)/(1+x^2) : ℝ) : ℂ)) := by
    unfold W
    rw [← e, Quaternion.coeComplex_mul, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe,
      ← Quaternion.coe_commutes]
    simp only [mul_assoc]
  have e1 : W m x s = K x*(B m*K s*B m) := by unfold W; simp only [mul_assoc]
  rw [e1, e2, forb_mul_left (coe_ne (K_ne x)), forb_mul_right (by exact_mod_cast hc)]

/-- The radicand. -/
def rad (e t : ℝ) : ℝ := (2*t+e)*((e*t-1)^2+t^2)

/-- The two neighbours: the values at `ε` and at `-ε`, where `e = ε ^ 2`. -/
noncomputable def rt (p : ℝ × ℝ) : ℝ :=
  ((p.1^2)^2*p.2-p.1^2-p.2+p.1*√(rad (p.1^2) p.2))/(p.2^2*(1+(p.1^2)^2))

theorem rad_pos {t e : ℝ} (he : 0 ≤ e) (t0 : 0 < t) : 0 < rad e t := by
  unfold rad; positivity

theorem forb_rt {m : ℝ} (hm : m^2 = 3) (ε : ℝ) {t : ℝ} (t0 : 0 < t) :
    Forb m (B m*K (rt (ε, t))*B m) (K (-ε^2)*B m*K t*B m) := by
  have he := sq_nonneg ε
  have h1 : (ε*√(rad (ε^2) t))^2 = ε^2*rad (ε^2) t := by
    rw [mul_pow, Real.sq_sqrt (rad_pos he t0).le]
  have h2 : rt (ε, t)*(t^2*(1+(ε^2)^2)) = (ε^2)^2*t-ε^2-t+ε*√(rad (ε^2) t) :=
    div_mul_cancel₀ _ (by positivity)
  generalize ε*√(rad (ε^2) t) = w at h1 h2
  generalize rt (ε, t) = s at h2 ⊢
  generalize ε^2 = e at he h1 h2 ⊢
  have hA : t^2*(1+e^2) ≠ 0 := by positivity
  have h3 : t^2*(1+e^2)*s^2-2*(e^2*t-e-t)*s+(1-2*e*t) = 0 := by
    have h4 : (t^2*(1+e^2))*(t^2*(1+e^2)*s^2-2*(e^2*t-e-t)*s+(1-2*e*t)) = 0 := by
      have h5 : (s*(t^2*(1+e^2))-(e^2*t-e-t))^2 = e*rad e t := by
        rw [h2]; linear_combination h1
      unfold rad at h5
      linear_combination h5
    exact (mul_eq_zero.mp h4).resolve_left hA
  rw [forb_circles, show m^6 = (m^2)^3 by ring, show m^4 = (m^2)^2 by ring, hm]
  linear_combination 768*h3

/-- Two neighbouring circles meet in the base point and in this second point. -/
theorem second_point {m : ℝ} (hm : m^2 = 3) (e : ℝ) :
    (B m*K (-(e/2))*B m*K (-e) : ℍ[ℝ]) = K e*B m*K (e/2)*B m := by
  ext <;> simp [B, K]
  · ring
  · linear_combination e*hm
  · ring
  · ring

end SphereFive
