import Conjectures.SumCurveMeasureComplete

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Law.clipping (h : Law n w) (c a : ℝ) (s : ℕ) :
    capped (times (c * Real.sqrt n) w) s ≤
      capped (times (a * Real.sqrt n) w) s + (|c^2-a^2|/2 * n)*Rohrbach.square w s := by
  rw [capped,capped,times_square,times_square,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),← min_add_add_right]
  have hp := h.toProfile.sq_pos s
  apply min_le_min
  · exact le_add_of_nonneg_right (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (c^2-a^2))
    (show 0 ≤ (n:ℝ)*Rohrbach.square w s by positivity)]

theorem curve_distance (hc : 0 < c) (ha : 0 < a) :
    curve c ≤ curve a + |c^2-a^2|/2 := by
  apply csSup_le ⟨0,zero_mem hc.le⟩
  rintro _ ⟨n,w,hn,h,hw,rfl⟩
  obtain ⟨u,hu,hl⟩ := h.fill hn hc hw
  have hh := sum_le_sum (s:=range (2*n)) (fun i _ => hu.clipping c a i)
  rw [sum_add_distrib,← mul_sum,← score,← score,← total,hu.area,mul_one] at hh
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul]
  refine (hl.trans hh).trans (add_le_add ?_ le_rfl)
  exact (hu.toProfile.times (by positivity : 0 ≤ a*Real.sqrt n)).le_curve hn
    (by rw [times_total,hu.mass,mul_one])

theorem continuity (hc : 0 < c) (ha : 0 < a) :
    |curve c-curve a| ≤ |c^2-a^2|/2 := by
  have hh := curve_distance ha hc
  rw [abs_sub_comm (a^2) (c^2)] at hh
  exact abs_le.mpr ⟨by linarith,by linarith [curve_distance hc ha]⟩

end
end SumCurve
