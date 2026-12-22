import Conjectures.CageLogSeries

/-! A damped distance on the unit circle. -/
namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

def chord (r : ℝ) (w : ℂ) : ℝ := ‖1 - (r : ℂ)*w‖

def damped (r : ℝ) (u v : ℂ) : ℝ :=
  Real.log (chord r (u*v)) + Real.log (chord r (u*conj v))

theorem chord_sq {r : ℝ} {w : ℂ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    (chord r w)^2 = (1-r)^2 + r*‖1-w‖^2 := by
  unfold chord
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq ((r:ℂ)*w),
    norm_mul,Complex.norm_of_nonneg hr,one_mul,Complex.conj_re,Complex.re_ofReal_mul,
    Complex.sq_norm (1-w),Complex.normSq_sub,Complex.normSq_eq_norm_sq w,hw,one_mul,
    Complex.conj_re,Complex.normSq_one]
  ring

theorem chord_lb {r : ℝ} {w : ℂ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    1-r ≤ chord r w := by
  have h := norm_sub_norm_le (1:ℂ) ((r:ℂ)*w)
  rw [norm_one,norm_mul,hw,mul_one,Complex.norm_of_nonneg hr] at h
  exact h

theorem chord_ge {r : ℝ} {w : ℂ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    Real.sqrt r * ‖1-w‖ ≤ chord r w := by
  have h₀ : 0 ≤ chord r w := norm_nonneg _
  have h : (Real.sqrt r * ‖1-w‖)^2 ≤ (chord r w)^2 := by
    rw [mul_pow,Real.sq_sqrt hr,chord_sq hr hw]
    linarith [sq_nonneg (1-r)]
  nlinarith only [h,h₀]

theorem factors {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖1-u*v‖ * ‖1-u*conj v‖ = |2*u.re - 2*v.re| := by
  have eq : (1-u*v) * (1-u*conj v) = (↑(2*u.re - 2*v.re) : ℂ) * u := by
    rw [Complex.ofReal_sub,← Complex.add_conj,← Complex.add_conj]
    have eu : u*conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; simp
    have ev : v*conj v = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]; simp
    linear_combination u^2 * ev - eu
  rw [← norm_mul,eq,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs]

end
end MooreGap.Cage.Energy
