import Conjectures.CageEnergyBasic

namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

variable {u v : ℂ} {r z x y : ℝ}

theorem product_lower (hr : 0 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    r * |2*u.re - 2*v.re| ≤ chord r (u*v) * chord r (u*conj v) := by
  rw [← factors hu hv]
  have h₁ : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,one_mul]
  have h₂ : ‖u*conj v‖ = 1 := by rw [norm_mul,Complex.norm_conj,hu,hv,one_mul]
  calc
    _ = (Real.sqrt r * ‖1-u*v‖)*(Real.sqrt r * ‖1-u*conj v‖) := by
      rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hr.le]
    _ ≤ _ := mul_le_mul (chord_ge hr.le h₁) (chord_ge hr.le h₂) (by positivity)
      (norm_nonneg _)

theorem damped_lower (hr : 0 < r) (hr' : r < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * Real.log (1-r) ≤ damped r u v := by
  have pos : 0 < 1 - r := sub_pos.mpr hr'
  rw [two_mul,damped]
  exact add_le_add (Real.log_le_log pos (chord_lb hr.le (by rw [norm_mul,hu,hv,one_mul])))
    (Real.log_le_log pos (chord_lb hr.le (by rw [norm_mul,Complex.norm_conj,hu,hv,one_mul])))

theorem pair_log (hz : 0 < z) (hr : 0 < r) (hr' : r < 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x = Real.sqrt z * (2*u.re)) (hy : y = Real.sqrt z * (2*v.re)) (hne : x ≠ y) :
    Real.log |x-y| ≤ Real.log z / 2 - Real.log r + damped r u v := by
  have hs := Real.sqrt_pos.mpr hz
  have p₁ : 0 < chord r (u*v) := (sub_pos.mpr hr').trans_le
    (chord_lb hr.le (by rw [norm_mul,hu,hv,one_mul]))
  have p₂ : 0 < chord r (u*conj v) := (sub_pos.mpr hr').trans_le
    (chord_lb hr.le (by rw [norm_mul,Complex.norm_conj,hu,hv,one_mul]))
  have diff : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h : r * |x-y| ≤ Real.sqrt z * (chord r (u*v)*chord r (u*conj v)) := by
    rw [hx,hy,← mul_sub,abs_mul,abs_of_pos hs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (product_lower hr hu hv) hs.le
  have l := Real.log_le_log (mul_pos hr diff) h
  rw [Real.log_mul hr.ne' diff.ne',Real.log_mul hs.ne' (mul_pos p₁ p₂).ne',
    Real.log_sqrt hz.le,Real.log_mul p₁.ne' p₂.ne'] at l
  unfold damped
  linarith only [l]

end
end MooreGap.Cage.Energy
